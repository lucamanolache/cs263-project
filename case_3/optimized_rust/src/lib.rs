pub const WORD_LENGTH: usize = 5;
const PATTERN_COUNT: usize = 243;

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

pub fn score_guess_against_answer(guess: &str, answer: &str) -> Pattern {
    assert_word(guess);
    assert_word(answer);

    score_words(guess.as_bytes(), answer.as_bytes())
}

fn score_words(guess: &[u8], answer: &[u8]) -> Pattern {
    let mut pattern = [Mark::Gray; WORD_LENGTH];
    let mut unmatched_answer_counts = [0_u8; 26];

    for i in 0..WORD_LENGTH {
        if guess[i] == answer[i] {
            pattern[i] = Mark::Green;
        } else {
            unmatched_answer_counts[letter_index(answer[i])] += 1;
        }
    }

    for i in 0..WORD_LENGTH {
        if pattern[i] == Mark::Green {
            continue;
        }

        let index = letter_index(guess[i]);
        if unmatched_answer_counts[index] > 0 {
            pattern[i] = Mark::Yellow;
            unmatched_answer_counts[index] -= 1;
        }
    }

    pattern
}

fn letter_index(letter: u8) -> usize {
    (letter - b'a') as usize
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
    assert_word(guess);
    let pattern_code = encode_pattern(pattern);

    candidates
        .iter()
        .filter(|candidate| {
            score_pattern_code(guess.as_bytes(), candidate.as_bytes()) == pattern_code
        })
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
    possible_guesses
        .iter()
        .map(|guess| score_guess_by_information(guess, candidates))
        .max_by(|a, b| compare_guess_scores(a, b, candidates))
}

pub fn solve_answer(words: &[String], answer: &str) -> Option<usize> {
    solve_answer_with_steps(words, answer).map(|steps| steps.len())
}

pub fn solve_answer_with_steps(words: &[String], answer: &str) -> Option<Vec<SolveStep>> {
    assert_word(answer);

    let word_bytes = encode_words(words);
    let mut candidate_indices: Vec<usize> = (0..words.len()).collect();
    let mut steps = Vec::new();

    for turn in 1..=6 {
        let guess = best_guess_for_indices(words, &word_bytes, &candidate_indices)?;
        let guess_word = guess.word.clone();
        let pattern = score_guess_against_answer(&guess_word, answer);
        let solved = guess_word == answer;

        steps.push(SolveStep {
            turn,
            guess,
            pattern,
        });

        if solved {
            return Some(steps);
        }

        candidate_indices =
            filter_candidate_indices(words, &word_bytes, &candidate_indices, &guess_word, pattern);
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

    let mut pattern_counts = [0_usize; PATTERN_COUNT];
    for answer in candidates {
        let pattern_code = score_pattern_code(guess.as_bytes(), answer.as_bytes());
        pattern_counts[pattern_code] += 1;
    }

    let bucket_scores = BucketScores::new(candidates.len());
    let (entropy_bits, expected_remaining) =
        score_from_pattern_counts(&pattern_counts, &bucket_scores);

    GuessScore {
        word: guess.to_string(),
        entropy_bits,
        expected_remaining,
    }
}

fn best_guess_for_indices(
    words: &[String],
    word_bytes: &[[u8; WORD_LENGTH]],
    candidate_indices: &[usize],
) -> Option<GuessScore> {
    if candidate_indices.is_empty() {
        return None;
    }

    let is_candidate = candidate_lookup(words.len(), candidate_indices);
    let bucket_scores = BucketScores::new(candidate_indices.len());
    let mut best_index = 0;
    let mut best_entropy = f64::NEG_INFINITY;
    let mut best_expected_remaining = f64::INFINITY;

    for guess_index in 0..words.len() {
        let (entropy, expected_remaining) =
            score_guess_for_indices(guess_index, word_bytes, candidate_indices, &bucket_scores);

        if is_better_guess(
            guess_index,
            entropy,
            expected_remaining,
            best_index,
            best_entropy,
            best_expected_remaining,
            words,
            &is_candidate,
        ) {
            best_index = guess_index;
            best_entropy = entropy;
            best_expected_remaining = expected_remaining;
        }
    }

    Some(GuessScore {
        word: words[best_index].clone(),
        entropy_bits: best_entropy,
        expected_remaining: best_expected_remaining,
    })
}

fn score_guess_for_indices(
    guess_index: usize,
    word_bytes: &[[u8; WORD_LENGTH]],
    candidate_indices: &[usize],
    bucket_scores: &BucketScores,
) -> (f64, f64) {
    let pattern_counts =
        count_feedback_patterns_for_indices(guess_index, word_bytes, candidate_indices);

    score_from_pattern_counts(&pattern_counts, bucket_scores)
}

fn filter_candidate_indices(
    words: &[String],
    word_bytes: &[[u8; WORD_LENGTH]],
    candidate_indices: &[usize],
    guess: &str,
    pattern: Pattern,
) -> Vec<usize> {
    let pattern_code = encode_pattern(pattern);
    let guess_index = words
        .iter()
        .position(|word| word == guess)
        .expect("guess came from word list");

    candidate_indices
        .iter()
        .copied()
        .filter(|&index| {
            score_pattern_code_fixed(&word_bytes[guess_index], &word_bytes[index]) == pattern_code
        })
        .collect()
}

fn count_feedback_patterns_for_indices(
    guess_index: usize,
    word_bytes: &[[u8; WORD_LENGTH]],
    candidate_indices: &[usize],
) -> [usize; PATTERN_COUNT] {
    let mut pattern_counts = [0_usize; PATTERN_COUNT];

    for &answer_index in candidate_indices {
        let pattern_code =
            score_pattern_code_fixed(&word_bytes[guess_index], &word_bytes[answer_index]);
        pattern_counts[pattern_code] += 1;
    }

    pattern_counts
}

fn encode_words(words: &[String]) -> Vec<[u8; WORD_LENGTH]> {
    words.iter().map(|word| encode_word(word)).collect()
}

fn encode_word(word: &str) -> [u8; WORD_LENGTH] {
    let bytes = word.as_bytes();
    [bytes[0], bytes[1], bytes[2], bytes[3], bytes[4]]
}

struct BucketScores {
    entropy_by_count: Vec<f64>,
    expected_remaining_by_count: Vec<f64>,
}

impl BucketScores {
    fn new(total_answers: usize) -> Self {
        let mut entropy_by_count = vec![0.0; total_answers + 1];
        let mut expected_remaining_by_count = vec![0.0; total_answers + 1];

        for count in 1..=total_answers {
            let probability = count as f64 / total_answers as f64;
            entropy_by_count[count] = probability * (1.0 / probability).log2();
            expected_remaining_by_count[count] = (count * count) as f64 / total_answers as f64;
        }

        Self {
            entropy_by_count,
            expected_remaining_by_count,
        }
    }
}

fn score_from_pattern_counts(
    pattern_counts: &[usize; PATTERN_COUNT],
    bucket_scores: &BucketScores,
) -> (f64, f64) {
    let mut entropy = 0.0;
    let mut expected_remaining = 0.0;

    for count in pattern_counts {
        entropy += bucket_scores.entropy_by_count[*count];
        expected_remaining += bucket_scores.expected_remaining_by_count[*count];
    }

    (entropy, expected_remaining)
}

fn encode_pattern(pattern: Pattern) -> usize {
    let mut code = 0;

    for mark in pattern {
        code = code * 3 + mark_value(mark);
    }

    code
}

fn score_pattern_code(guess: &[u8], answer: &[u8]) -> usize {
    let mut marks = [0_u8; WORD_LENGTH];
    let mut unmatched_answer_counts = [0_u8; 26];

    for i in 0..WORD_LENGTH {
        if guess[i] == answer[i] {
            marks[i] = 2;
        } else {
            unmatched_answer_counts[letter_index(answer[i])] += 1;
        }
    }

    for i in 0..WORD_LENGTH {
        if marks[i] == 2 {
            continue;
        }

        let index = letter_index(guess[i]);
        if unmatched_answer_counts[index] > 0 {
            marks[i] = 1;
            unmatched_answer_counts[index] -= 1;
        }
    }

    let mut code = 0;
    for mark in marks {
        code = code * 3 + mark as usize;
    }

    code
}

fn score_pattern_code_fixed(guess: &[u8; WORD_LENGTH], answer: &[u8; WORD_LENGTH]) -> usize {
    score_pattern_code(guess, answer)
}

fn mark_value(mark: Mark) -> usize {
    match mark {
        Mark::Gray => 0,
        Mark::Yellow => 1,
        Mark::Green => 2,
    }
}

fn compare_guess_scores(
    a: &GuessScore,
    b: &GuessScore,
    candidates: &[String],
) -> std::cmp::Ordering {
    a.entropy_bits
        .total_cmp(&b.entropy_bits)
        .then_with(|| b.expected_remaining.total_cmp(&a.expected_remaining))
        .then_with(|| {
            candidates
                .contains(&a.word)
                .cmp(&candidates.contains(&b.word))
        })
        .then_with(|| b.word.cmp(&a.word))
}

fn is_better_guess(
    guess_index: usize,
    entropy: f64,
    expected_remaining: f64,
    best_index: usize,
    best_entropy: f64,
    best_expected_remaining: f64,
    words: &[String],
    is_candidate: &[bool],
) -> bool {
    entropy
        .total_cmp(&best_entropy)
        .then_with(|| best_expected_remaining.total_cmp(&expected_remaining))
        .then_with(|| is_candidate[guess_index].cmp(&is_candidate[best_index]))
        .then_with(|| words[best_index].cmp(&words[guess_index]))
        .is_gt()
}

fn candidate_lookup(word_count: usize, candidate_indices: &[usize]) -> Vec<bool> {
    let mut lookup = vec![false; word_count];

    for &index in candidate_indices {
        lookup[index] = true;
    }

    lookup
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
