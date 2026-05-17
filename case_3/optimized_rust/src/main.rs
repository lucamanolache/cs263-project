use std::env;
use std::fs;
use std::io::{self, Write};

use wordle_solver_faster::{
    filter_candidates, is_word, normalize_words, parse_pattern, pattern_to_string,
    solve_answer_with_steps, GuessScore,
};

const DEFAULT_WORDS: &str = include_str!("words.txt");

fn main() {
    let config = match Config::from_args(env::args().skip(1).collect()) {
        Ok(config) => config,
        Err(message) => {
            eprintln!("{message}");
            print_usage();
            std::process::exit(2);
        }
    };

    let all_words = match load_words(config.words_file.as_deref()) {
        Ok(words) => words,
        Err(message) => {
            eprintln!("{message}");
            std::process::exit(1);
        }
    };

    if all_words.is_empty() {
        eprintln!("word list is empty");
        std::process::exit(1);
    }

    match config.mode {
        Mode::Suggest => suggest_interactively(all_words),
        Mode::SolveAnswer(answer) => solve_known_answer(all_words, &answer),
    }
}

struct Config {
    words_file: Option<String>,
    mode: Mode,
}

enum Mode {
    Suggest,
    SolveAnswer(String),
}

impl Config {
    fn from_args(args: Vec<String>) -> Result<Self, String> {
        let mut words_file = None;
        let mut answer = None;
        let mut i = 0;

        while i < args.len() {
            match args[i].as_str() {
                "--words" => {
                    i += 1;
                    words_file = Some(args.get(i).ok_or("--words needs a file path")?.to_string());
                }
                "--answer" => {
                    i += 1;
                    let value = args.get(i).ok_or("--answer needs a five-letter word")?;
                    answer = Some(value.to_ascii_lowercase());
                }
                "--help" | "-h" => {
                    print_usage();
                    std::process::exit(0);
                }
                other => return Err(format!("unknown argument: {other}")),
            }

            i += 1;
        }

        let mode = match answer {
            Some(answer) => {
                if !is_word(&answer) {
                    return Err("--answer must be five lowercase ascii letters".to_string());
                }
                Mode::SolveAnswer(answer)
            }
            None => Mode::Suggest,
        };

        Ok(Self { words_file, mode })
    }
}

fn load_words(path: Option<&str>) -> Result<Vec<String>, String> {
    match path {
        Some(path) => {
            let text = fs::read_to_string(path)
                .map_err(|error| format!("could not read word list {path}: {error}"))?;
            Ok(normalize_words(&text))
        }
        None => Ok(normalize_words(DEFAULT_WORDS)),
    }
}

fn suggest_interactively(all_words: Vec<String>) {
    let mut candidates = all_words.clone();

    println!("Loaded {} possible answers.", candidates.len());
    println!("Enter feedback as g/y/b, for example bbyyg. Press enter on an empty guess to quit.");

    loop {
        print_recommendations(&all_words, &candidates);

        let guess = prompt("guess> ");
        if guess.trim().is_empty() {
            break;
        }

        let guess = guess.trim().to_ascii_lowercase();
        if !is_word(&guess) {
            println!("Please enter a five-letter lowercase word.");
            continue;
        }

        let feedback = prompt("feedback> ");
        let pattern = match parse_pattern(&feedback) {
            Ok(pattern) => pattern,
            Err(message) => {
                println!("{message}");
                continue;
            }
        };

        candidates = filter_candidates(&candidates, &guess, pattern);
        println!("{} candidates remain.", candidates.len());

        if candidates.len() <= 20 {
            println!("candidates: {}", candidates.join(", "));
        }

        if candidates.len() <= 1 {
            break;
        }
    }
}

fn solve_known_answer(all_words: Vec<String>, answer: &str) {
    if !all_words.iter().any(|word| word == answer) {
        println!("Answer {answer} is not in the loaded word list.");
        return;
    }

    let Some(steps) = solve_answer_with_steps(&all_words, answer) else {
        println!("Did not solve within six guesses.");
        return;
    };

    for step in &steps {
        println!(
            "{turn}. {} -> {} ({:.3} bits, expected {:.2} remaining)",
            step.guess.word,
            pattern_to_string(step.pattern),
            step.guess.entropy_bits,
            step.guess.expected_remaining,
            turn = step.turn
        );
    }

    println!("Solved in {} guesses.", steps.len());
}

fn print_recommendations(all_words: &[String], candidates: &[String]) {
    if candidates.is_empty() {
        println!("No candidates match the entered feedback.");
        return;
    }

    println!();
    println!(
        "Top guesses with {} candidates remaining:",
        candidates.len()
    );

    let mut scores = wordle_solver_faster::rank_guesses(all_words, candidates);
    scores.truncate(10);

    for GuessScore {
        word,
        entropy_bits,
        expected_remaining,
    } in scores
    {
        println!("  {word}: {entropy_bits:.3} bits, expected {expected_remaining:.2} remaining");
    }
}

fn prompt(label: &str) -> String {
    print!("{label}");
    io::stdout().flush().expect("stdout flush failed");

    let mut input = String::new();
    io::stdin()
        .read_line(&mut input)
        .expect("stdin read failed");
    input
}

fn print_usage() {
    eprintln!("Usage:");
    eprintln!("  cargo run -p wordle_solver");
    eprintln!("  cargo run -p wordle_solver -- --answer crane");
    eprintln!("  cargo run -p wordle_solver -- --words path/to/words.txt");
}
