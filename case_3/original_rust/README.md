# Wordle Solver

This crate contains a simple Wordle solver that ranks guesses using information theory.

## Requirements

- Rust with Cargo installed.
- Run commands from the workspace root:

```sh
cd /Users/luca/code/personal/263/rust-programs
```

No external Rust dependencies are required.

## Word Lists

The crate includes two word lists:

- `src/words.txt`: a small built-in list used by default.
- `large_words.txt`: a larger valid-guess list downloaded from `tabatkins/wordle-list`.

The larger list has 14,855 loaded words. It is useful for experiments, but it is much slower because this solver intentionally favors readable code over performance.

## Solve One Answer

Use `--answer` with a five-letter lowercase word from the built-in word list:

```sh
cargo run -p wordle_solver -- --answer crane
```

Example output:

```text
1. trace -> bggyg (6.151 bits, expected 7.15 remaining)
2. crane -> ggggg (0.000 bits, expected 1.00 remaining)
Solved in 2 guesses.
```

The feedback letters mean:

- `g`: green
- `y`: yellow
- `b`: gray / black

## Time One Answer

Run the benchmark binary in release mode. Use `--only-answer` when you only want the timing for `solve_answer(words, answer)`:

```sh
cargo run --release -p wordle_solver --bin benchmark -- --answer crane --only-answer
```

This prints how long `solve_answer(words, answer)` takes for that answer, plus a few related benchmark numbers.

To time the larger list:

```sh
cargo run --release -p wordle_solver --bin benchmark -- --words wordle_solver/large_words.txt --answer crane --only-answer
```

Expect this to be much slower than the default list.

## Custom Word List

Pass a file containing one word per line:

```sh
cargo run -p wordle_solver -- --words path/to/words.txt --answer crane
cargo run --release -p wordle_solver --bin benchmark -- --words path/to/words.txt --answer crane --only-answer
```

Only five-letter ASCII words are loaded. Other lines are ignored.
