# Case 4: Matrix Multiplication

## Contents

- `original_rust/`: naive matrix multiplication crate.
- `optimized_rust/`: blocked matrix multiplication crate.
- `proof/`: Lean project containing generated Aeneas translations and the
  `matmul_equiv` proof restored from commit `82cfc3a`.

## Main Proof Result

- `matmul_equiv`: proves the naive and blocked Aeneas translations return the
  same `Result` under explicit shape, blocked-control, and `i32` safety
  preconditions.
