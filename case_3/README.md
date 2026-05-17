# Case 3: Wordle Solver

## Contents

- `original_rust/`: direct Wordle solver crate.
- `optimized_rust/`: faster Wordle solver crate.
- `proof/`: proof-oriented Wordle model, equivalence contract, and Aeneas
  translation findings.

## Proof Notes

The included Lean files model the solver-level equivalence contract. The
`aeneas-wordle-findings.md` note records why the full Rust programs were not
directly translated into a complete Aeneas-backed Lean proof.
