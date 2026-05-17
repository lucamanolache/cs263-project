use std::env;
use std::fs;
use std::hint::black_box;
use std::time::{Duration, Instant};

use wordle_solver_faster::{
    filter_candidates, is_word, normalize_words, rank_guesses, score_guess_against_answer,
    solve_answer,
};

const DEFAULT_WORDS: &str = include_str!("../words.txt");

fn main() {
    let config = match Config::from_args(env::args().skip(1).collect()) {
        Ok(config) => config,
        Err(message) => {
            eprintln!("{message}");
            print_usage();
            std::process::exit(2);
        }
    };

    let words = match load_words(config.words_file.as_deref()) {
        Ok(words) => words,
        Err(message) => {
            eprintln!("{message}");
            std::process::exit(1);
        }
    };

    if words.is_empty() {
        eprintln!("word list is empty");
        std::process::exit(1);
    }

    println!("Benchmarking with {} words.", words.len());
    println!("Each benchmark runs {} time(s).", config.runs);
    println!();

    if config.only_answer {
        benchmark_solve_answer(&words, &config.answer, config.runs);
    } else {
        benchmark_rank_all_guesses(&words, config.runs);
        benchmark_filter_candidates(&words, config.runs);
        benchmark_solve_answer(&words, &config.answer, config.runs);
        benchmark_solve_all_answers(&words, config.runs);
    }
}

struct Config {
    words_file: Option<String>,
    runs: usize,
    answer: String,
    only_answer: bool,
}

impl Config {
    fn from_args(args: Vec<String>) -> Result<Self, String> {
        let mut words_file = None;
        let mut runs = 1;
        let mut answer = "crane".to_string();
        let mut only_answer = false;
        let mut i = 0;

        while i < args.len() {
            match args[i].as_str() {
                "--words" => {
                    i += 1;
                    words_file = Some(args.get(i).ok_or("--words needs a file path")?.to_string());
                }
                "--runs" => {
                    i += 1;
                    let raw_runs = args.get(i).ok_or("--runs needs a positive integer")?;
                    runs = raw_runs
                        .parse()
                        .map_err(|_| "--runs needs a positive integer")?;
                    if runs == 0 {
                        return Err("--runs needs a positive integer".to_string());
                    }
                }
                "--answer" => {
                    i += 1;
                    answer = args
                        .get(i)
                        .ok_or("--answer needs a five-letter word")?
                        .to_ascii_lowercase();
                    if !is_word(&answer) {
                        return Err("--answer needs a five-letter lowercase ascii word".to_string());
                    }
                }
                "--only-answer" => {
                    only_answer = true;
                }
                "--help" | "-h" => {
                    print_usage();
                    std::process::exit(0);
                }
                other => return Err(format!("unknown argument: {other}")),
            }

            i += 1;
        }

        Ok(Self {
            words_file,
            runs,
            answer,
            only_answer,
        })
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

fn benchmark_rank_all_guesses(words: &[String], runs: usize) {
    let duration = time_repeatedly(runs, || {
        let scores = rank_guesses(words, words);
        black_box(scores);
    });

    print_result("rank all guesses", duration, runs);
}

fn benchmark_filter_candidates(words: &[String], runs: usize) {
    let guess = choose_existing_word(words, "trace");
    let answer = choose_existing_word(words, "crane");
    let pattern = score_guess_against_answer(guess, answer);

    let duration = time_repeatedly(runs, || {
        let candidates = filter_candidates(words, guess, pattern);
        black_box(candidates);
    });

    print_result("filter candidates", duration, runs);
}

fn benchmark_solve_answer(words: &[String], answer: &str, runs: usize) {
    if !words.iter().any(|word| word == answer) {
        println!("solve one answer:");
        println!("  skipped: {answer} is not in the loaded word list");
        println!();
        return;
    }

    let mut last_result = None;
    let duration = time_repeatedly(runs, || {
        last_result = solve_answer(words, answer);
        black_box(last_result);
    });

    print_result(&format!("solve one answer ({answer})"), duration, runs);
    match last_result {
        Some(turns) => println!("  guesses: {turns}"),
        None => println!("  guesses: not solved within 6 turns"),
    }
    println!();
}

fn benchmark_solve_all_answers(words: &[String], runs: usize) {
    let mut total_guesses = 0;
    let mut solved_answers = 0;

    let duration = time_repeatedly(runs, || {
        let result = solve_all_answers_once(words);
        total_guesses += result.total_guesses;
        solved_answers += result.solved_answers;
        black_box(result);
    });

    print_result("solve every answer", duration, runs);
    println!("  solved: {}/{}", solved_answers, words.len() * runs);
    println!(
        "  average guesses for solved answers: {:.2}",
        total_guesses as f64 / solved_answers.max(1) as f64
    );
}

#[derive(Clone, Copy)]
struct SolveAllResult {
    solved_answers: usize,
    total_guesses: usize,
}

fn solve_all_answers_once(words: &[String]) -> SolveAllResult {
    let mut solved_answers = 0;
    let mut total_guesses = 0;

    for answer in words {
        if let Some(turns) = solve_answer(words, answer) {
            solved_answers += 1;
            total_guesses += turns;
        }
    }

    SolveAllResult {
        solved_answers,
        total_guesses,
    }
}

fn choose_existing_word<'a>(words: &'a [String], preferred: &'a str) -> &'a str {
    words
        .iter()
        .find(|word| word.as_str() == preferred)
        .map(|word| word.as_str())
        .unwrap_or_else(|| words[0].as_str())
}

fn time_repeatedly(runs: usize, mut work: impl FnMut()) -> Duration {
    let start = Instant::now();

    for _ in 0..runs {
        work();
    }

    start.elapsed()
}

fn print_result(name: &str, duration: Duration, runs: usize) {
    println!("{name}:");
    println!("  total:   {}", format_duration(duration));
    println!("  average: {}", format_duration(duration / runs as u32));
    println!();
}

fn format_duration(duration: Duration) -> String {
    let seconds = duration.as_secs_f64();

    if seconds >= 1.0 {
        format!("{seconds:.3} s")
    } else if seconds >= 0.001 {
        format!("{:.3} ms", seconds * 1_000.0)
    } else {
        format!("{:.3} us", seconds * 1_000_000.0)
    }
}

fn print_usage() {
    eprintln!("Usage:");
    eprintln!("  cargo run --release -p wordle_solver --bin benchmark");
    eprintln!("  cargo run --release -p wordle_solver --bin benchmark -- --runs 5");
    eprintln!("  cargo run --release -p wordle_solver --bin benchmark -- --answer crane");
    eprintln!(
        "  cargo run --release -p wordle_solver --bin benchmark -- --answer crane --only-answer"
    );
    eprintln!(
        "  cargo run --release -p wordle_solver --bin benchmark -- --words path/to/words.txt"
    );
}
