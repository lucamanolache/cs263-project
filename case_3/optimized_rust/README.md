# Faster Wordle Solver

This crate contains a single-threaded Wordle solver that ranks guesses using information theory.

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

The larger list has 14,855 loaded words.

## Optimization Notes

This version is optimized for a single thread and does not use SIMD.

Key changes from the readable `wordle_solver` version:

- Uses fixed 243-entry feedback buckets instead of hash maps or grouped vectors.
- Encodes each Wordle feedback pattern as a base-3 integer.
- Finds the best guess by scanning once instead of building and sorting a full ranked list.
- Tracks remaining candidates by word index instead of cloning candidate strings each turn.
- Pre-encodes words as `[u8; 5]` during solving.
- Precomputes entropy and expected-remaining contributions for each bucket size per candidate set.

Measured on the large 14,855-word list for `crane`:

```text
readable wordle_solver:        30.496 s, 5 guesses
optimized wordle_solver_faster: 1.899 s, 5 guesses
```

That is about a 16x improvement for this benchmark.

## Solve One Answer

Use `--answer` with a five-letter lowercase word from the built-in word list:

```sh
cargo run -p wordle_solver_faster -- --answer crane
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
cargo run --release -p wordle_solver_faster --bin benchmark -- --answer crane --only-answer
```

This prints how long `solve_answer(words, answer)` takes for that answer, plus a few related benchmark numbers.

To time the larger list:

```sh
cargo run --release -p wordle_solver_faster --bin benchmark -- --words wordle_solver_faster/large_words.txt --answer crane --only-answer
```

## Custom Word List

Pass a file containing one word per line:

```sh
cargo run -p wordle_solver_faster -- --words path/to/words.txt --answer crane
cargo run --release -p wordle_solver_faster --bin benchmark -- --words path/to/words.txt --answer crane --only-answer
```

Only five-letter ASCII words are loaded. Other lines are ignored.
