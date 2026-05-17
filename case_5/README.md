# Case 5: `symm`

This case study contains the original Rust implementation, the optimized Rust
implementation, and the Lean proof that relates them.

## Contents

- `original_rust/`
  - Original Rust crate.
  - Main implementation: `src/lib.rs`.
  - Includes the comparison test in `tests/against_nalgebra.rs`.

- `optimized_rust/`
  - Optimized Rust crate.
  - Main implementation: `src/lib.rs`.
  - Includes the comparison test in `tests/against_nalgebra.rs`.
  - `OPTIMIZATION_NOTES.md` summarizes the optimization and benchmark result.

- `proof/`
  - Lean proof project.
  - Proof entry point: `LeanVerify/Equivalence.lean`.
  - Generated translations used by the proof:
    - `LeanVerify/SymmOriginal.lean`
    - `LeanVerify/SymmOptimized.lean`

## Main Proof Results

- `symm_equivalence_right_side`: unconditional equivalence for `Side::Right`.
- `symm_equivalence_left_side`: conditional equivalence for `Side::Left` when
  both implementations succeed.
