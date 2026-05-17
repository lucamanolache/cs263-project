# Optimization Notes

Changed file:

- `src/lib.rs`

Summary:

- Reworked `symm` to split the `Side::Left` and `Side::Right` cases into separate loop nests.
- For `Side::Left`, the function now computes one output row at a time using a reusable `sums` buffer. This keeps reads from `B` contiguous while accumulating across `k`.
- For `Side::Right`, the function uses the already-validated symmetry of `A` to read `A` by row instead of by column, improving cache locality.
- The implementation stays safe Rust and keeps the core loops explicit and structurally simple.

Verification:

- Ran `cargo test` from the `optimized` directory.
- Result: all unit tests, integration tests, and doc tests passed.

Benchmark:

- Command: `cargo test --release --test against_nalgebra -- --ignored --nocapture`
- Original warmed benchmark average: about `1.50ms`
- Optimized warmed benchmark average: about `0.285ms`
- Measured speedup on the provided 160x160 left-side benchmark: about `5.3x`
