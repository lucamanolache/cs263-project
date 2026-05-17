use std::collections::HashMap;

pub const WORD_LENGTH: usize = 5;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Mark {
    Gray,
    Yellow,
    Green,
}

pub type Pattern = [Mark; WORD_LENGTH];

#[derive(Clone, Debug)]
pub struct GuessScore {
    pub word: String,
    pub entropy_bits: f64,
    pub expected_remaining: f64,
}

#[derive(Clone, Debug)]
pub struct SolveStep {
    pub turn: usize,
    pub guess: GuessScore,
    pub pattern: Pattern,
}

#[derive(Clone, Debug)]
struct FeedbackGroup {
    pattern: Pattern,
    answers: Vec<String>,
}

pub fn score_guess_against_answer(guess: &str, answer: &str) -> Pattern {
    assert_word(guess);
    assert_word(answer);

    let guess = guess.as_bytes();
    let answer = answer.as_bytes();
    let mut pattern = [Mark::Gray; WORD_LENGTH];
    let mut unmatched_answer_counts: HashMap<u8, usize> = HashMap::new();

    for i in 0..WORD_LENGTH {
        if guess[i] == answer[i] {
            pattern[i] = Mark::Green;
        } else {
            *unmatched_answer_counts.entry(answer[i]).or_insert(0) += 1;
        }
    }

    for i in 0..WORD_LENGTH {
        if pattern[i] == Mark::Green {
            continue;
        }

        if let Some(count) = unmatched_answer_counts.get_mut(&guess[i]) {
            if *count > 0 {
                pattern[i] = Mark::Yellow;
                *count -= 1;
            }
        }
    }

    pattern
}

pub fn parse_pattern(text: &str) -> Result<Pattern, String> {
    let normalized = text.trim().to_ascii_lowercase();
    if normalized.len() != WORD_LENGTH {
        return Err(format!(
            "pattern must have exactly {WORD_LENGTH} characters"
        ));
    }

    let mut pattern = [Mark::Gray; WORD_LENGTH];
    for (i, byte) in normalized.bytes().enumerate() {
        pattern[i] = Mark::from_feedback_byte(byte)?;
    }

    Ok(pattern)
}

pub fn pattern_to_string(pattern: Pattern) -> String {
    pattern.iter().map(|mark| mark.feedback_char()).collect()
}

pub fn filter_candidates(candidates: &[String], guess: &str, pattern: Pattern) -> Vec<String> {
    candidates
        .iter()
        .filter(|candidate| score_guess_against_answer(guess, candidate) == pattern)
        .cloned()
        .collect()
}

pub fn rank_guesses(possible_guesses: &[String], candidates: &[String]) -> Vec<GuessScore> {
    if candidates.is_empty() {
        return Vec::new();
    }

    let mut scores: Vec<GuessScore> = possible_guesses
        .iter()
        .map(|guess| score_guess_by_information(guess, candidates))
        .collect();

    scores.sort_by(|a, b| {
        b.entropy_bits
            .total_cmp(&a.entropy_bits)
            .then_with(|| a.expected_remaining.total_cmp(&b.expected_remaining))
            .then_with(|| {
                candidates
                    .contains(&b.word)
                    .cmp(&candidates.contains(&a.word))
            })
            .then_with(|| a.word.cmp(&b.word))
    });

    scores
}

pub fn best_guess(possible_guesses: &[String], candidates: &[String]) -> Option<GuessScore> {
    rank_guesses(possible_guesses, candidates)
        .into_iter()
        .next()
}

pub fn solve_answer(words: &[String], answer: &str) -> Option<usize> {
    solve_answer_with_steps(words, answer).map(|steps| steps.len())
}

pub fn solve_answer_with_steps(words: &[String], answer: &str) -> Option<Vec<SolveStep>> {
    assert_word(answer);

    let mut candidates = words.to_vec();
    let mut steps = Vec::new();

    for turn in 1..=6 {
        let guess = best_guess(words, &candidates)?;
        let pattern = score_guess_against_answer(&guess.word, answer);
        let solved = guess.word == answer;

        steps.push(SolveStep {
            turn,
            guess,
            pattern,
        });

        if solved {
            return Some(steps);
        }

        candidates = filter_candidates(&candidates, &steps.last().unwrap().guess.word, pattern);
    }

    None
}

pub fn score_guess_by_information(guess: &str, candidates: &[String]) -> GuessScore {
    assert_word(guess);

    if candidates.is_empty() {
        return GuessScore {
            word: guess.to_string(),
            entropy_bits: 0.0,
            expected_remaining: 0.0,
        };
    }

    let feedback_groups = group_answers_by_feedback(guess, candidates);
    let entropy_bits = entropy_of_feedback_groups(&feedback_groups, candidates.len());
    let expected_remaining = expected_remaining_answers(&feedback_groups, candidates.len());

    GuessScore {
        word: guess.to_string(),
        entropy_bits,
        expected_remaining,
    }
}

fn group_answers_by_feedback(guess: &str, possible_answers: &[String]) -> Vec<FeedbackGroup> {
    let mut groups = Vec::new();

    for answer in possible_answers {
        let pattern = score_guess_against_answer(guess, answer);
        add_answer_to_feedback_group(&mut groups, pattern, answer);
    }

    groups
}

fn add_answer_to_feedback_group(groups: &mut Vec<FeedbackGroup>, pattern: Pattern, answer: &str) {
    for group in groups.iter_mut() {
        if group.pattern == pattern {
            group.answers.push(answer.to_string());
            return;
        }
    }

    groups.push(FeedbackGroup {
        pattern,
        answers: vec![answer.to_string()],
    });
}

fn entropy_of_feedback_groups(groups: &[FeedbackGroup], total_answers: usize) -> f64 {
    groups
        .iter()
        .map(|group| probability_of_group(group, total_answers))
        .map(information_from_probability)
        .sum()
}

fn information_from_probability(probability: f64) -> f64 {
    probability * (1.0 / probability).log2()
}

fn expected_remaining_answers(groups: &[FeedbackGroup], total_answers: usize) -> f64 {
    groups
        .iter()
        .map(|group| {
            let probability = probability_of_group(group, total_answers);
            let remaining_answers_if_seen = group.answers.len() as f64;

            probability * remaining_answers_if_seen
        })
        .sum()
}

fn probability_of_group(group: &FeedbackGroup, total_answers: usize) -> f64 {
    group.answers.len() as f64 / total_answers as f64
}

pub fn normalize_words(text: &str) -> Vec<String> {
    let mut words = Vec::new();

    for raw_word in text.lines() {
        let word = raw_word.trim().to_ascii_lowercase();
        if word.len() == WORD_LENGTH && word.bytes().all(|byte| byte.is_ascii_lowercase()) {
            words.push(word);
        }
    }

    words.sort();
    words.dedup();
    words
}

pub fn is_word(word: &str) -> bool {
    word.len() == WORD_LENGTH && word.bytes().all(|byte| byte.is_ascii_lowercase())
}

fn assert_word(word: &str) {
    assert!(
        is_word(word),
        "word must be {WORD_LENGTH} lowercase ascii letters: {word}"
    );
}

impl Mark {
    fn from_feedback_byte(byte: u8) -> Result<Self, String> {
        match byte {
            b'g' => Ok(Mark::Green),
            b'y' => Ok(Mark::Yellow),
            b'b' | b'.' | b'x' => Ok(Mark::Gray),
            _ => Err(
                "pattern must contain only g for green, y for yellow, and b for gray".to_string(),
            ),
        }
    }

    fn feedback_char(self) -> char {
        match self {
            Mark::Gray => 'b',
            Mark::Yellow => 'y',
            Mark::Green => 'g',
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scores_all_green() {
        assert_eq!(
            score_guess_against_answer("crane", "crane"),
            [Mark::Green; WORD_LENGTH]
        );
    }

    #[test]
    fn handles_duplicate_letters_in_guess() {
        assert_eq!(
            pattern_to_string(score_guess_against_answer("allee", "apple")),
            "gybbg"
        );
    }

    #[test]
    fn handles_duplicate_letters_in_answer() {
        assert_eq!(
            pattern_to_string(score_guess_against_answer("spare", "array")),
            "bbyyb"
        );
    }

    #[test]
    fn filters_candidates_by_observed_pattern() {
        let candidates = normalize_words("crane\nslate\ntrace\ncrate\n");
        let pattern = score_guess_against_answer("crane", "crate");

        assert_eq!(
            filter_candidates(&candidates, "crane", pattern),
            vec!["crate"]
        );
    }

    #[test]
    fn ranks_a_guess() {
        let candidates = normalize_words("crane\nslate\ntrace\ncrate\n");
        let score = best_guess(&candidates, &candidates).unwrap();

        assert!(candidates.contains(&score.word));
        assert!(score.entropy_bits >= 0.0);
        assert!(score.expected_remaining >= 1.0);
    }

    #[test]
    fn solves_an_answer() {
        let candidates = normalize_words("crane\nslate\ntrace\ncrate\n");

        assert!(matches!(solve_answer(&candidates, "crane"), Some(1..=6)));
    }
}
