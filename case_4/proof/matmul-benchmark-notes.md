# Matrix Multiplication Benchmark Notes

## Goal

This benchmark compares two integer matrix multiplication implementations under
`rust-programs/`:

- `matmul_naive`: a direct, intentionally unoptimized three-loop matrix
  multiplication.
- `matmul_blocked`: a loop-reordered and blocked implementation intended to be
  more cache efficient while still staying close enough to the original
  algorithm to be a reasonable equivalence target for Aeneas/Lean.

Both crates expose the same public function signature:

```rust
pub fn matmul(a: &[i32], b: &[i32], rows: usize, inner: usize, cols: usize) -> Vec<i32>
```

Matrices are stored in flat row-major `Vec<i32>` buffers.

## Naive Version

The naive implementation uses the textbook loop order:

```text
for i in rows
  for j in cols
    for k in inner
      c[i, j] += a[i, k] * b[k, j]
```

This is simple and easy to reason about, but it has poor locality for `b`.
For fixed `j`, the inner loop walks down a column of `b`, which jumps by
`cols` elements each access in row-major memory.

## Blocked Version

The blocked implementation uses tiled loops over `i`, `k`, and `j`, with the
innermost loop walking `j`:

```text
for ii in row blocks
  for kk in inner blocks
    for jj in col blocks
      for i in ii block
        for k in kk block
          for j in jj block
            c[i, j] += a[i, k] * b[k, j]
```

This improves cache behavior because the innermost loop accesses both `b[k, j]`
and `c[i, j]` contiguously. The current block size is `256`, chosen from local
benchmarking. The code also precomputes row offsets inside the loops to avoid
repeating index multiplications in the innermost loop.

## Benchmark Command

Benchmarks were run from `rust-programs/` with:

```sh
cargo run --release -p matmul_bench --bin benchmark -- --size SIZE --runs RUNS
```

The benchmark binary checks that the naive and blocked outputs match before
timing them.

## Timings

Local timings on May 5, 2026:

| Matrix size | Runs | Naive average | Blocked average | Speedup |
|---:|---:|---:|---:|---:|
| `64x64` | 5 | `130.658 us` | `52.241 us` | `2.50x` |
| `128x128` | 5 | `882.908 us` | `202.116 us` | `4.37x` |
| `256x256` | 3 | `9.948 ms` | `1.203 ms` | `8.27x` |
| `512x512` | 2 | `76.982 ms` | `11.385 ms` | `6.76x` |
| `1024x1024` | 1 | `862.302 ms` | `92.426 ms` | `9.33x` |

## Block Size Sweep

The benchmark binary also includes benchmark-only variants for block sizes
`8`, `32`, `64`, `128`, and `256`. On the local runs, block size `256`
performed best or near-best for the tested square matrix sizes.

For `1024x1024`, representative averages were:

| Variant | Average |
|---|---:|
| Naive | `862.302 ms` |
| Block `8` | `540.743 ms` |
| Block `32` | `277.485 ms` |
| Block `64` | `148.120 ms` |
| Block `128` | `94.856 ms` |
| Block `256` | `92.326 ms` |

## Compile Flags

I also tried:

```sh
RUSTFLAGS="-C target-cpu=native" cargo run --release -p matmul_bench --bin benchmark -- --size 512 --runs 2
```

That did not materially change the result on this machine. The main speedup
came from changing memory access patterns, especially switching the hot loop to
contiguous `j` traversal and using a larger block size.
