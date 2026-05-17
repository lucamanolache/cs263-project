# Proving Naive ≡ Blocked Matmul in Lean (via Aeneas)

A writeup of what it took to prove `matmul_naive.matmul` and
`matmul_blocked.matmul` (Aeneas translations of two Rust matrix multiplication
implementations) produce the same `Result` value.

The full proof lives in `lean-verify/LeanVerify/Equivalence.lean` (~2740 lines).

## Theorem

```lean
theorem matmul_equiv
    (a b : Slice Std.I32) (rows inner cols : Std.Usize)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hControl : MatmulBlockedControlOk rows inner cols)
    (hSafe : MatmulSafe a b rows inner cols) :
    matmul_naive.matmul a b rows inner cols =
      matmul_blocked.matmul a b rows inner cols
```

`#print axioms matmul_equiv` shows it depends only on `propext`,
`Classical.choice`, `Quot.sound` — i.e., the standard Lean 4 core axioms. No
`sorry`, no custom axioms.

## What the three preconditions encode

- `MatmulInputsOk` — `a.length = rows*inner`, `b.length = inner*cols`,
  `rows*cols ≤ Usize.max`. Lets the i-loop, j-loop, k-loop indices stay in
  range without arithmetic overflow.
- `MatmulBlockedControlOk` — `rows + 256`, `inner + 256`, `cols + 256` each fit
  in `Usize.max`. Needed so the blocked driver's `ii += 256`, `kk += 256`,
  `jj += 256` updates don't overflow at the loop edges.
- `MatmulSafe` — for every `(i, j, k)` with `i<rows`, `j<cols`, `k<inner`,
  both `a[i*inner+k] * b[k*cols+j]` and the running partial sum
  `dotPrefix(...k+1)` fit in `[I32.min, I32.max]`. This is the substantive
  per-element bound; without it, *both* implementations would `fail` (with
  `Error.integerOverflow`), and the equality would only hold up to "both
  fail with the same error" reasoning, which is left out.

## The structural insight

For each cell `(i, j)`, both implementations visit `k = 0, 1, ..., inner-1`
**in order**, so the per-cell partial-sum sequence is identical in both. The
implementations only differ in the **order across cells**. Under
`MatmulSafe` the partial sums fit in `i32` for every cell, so neither
implementation overflows, and both write `dotPrefix(...inner)` into each cell.
Equality of the resulting `Vec`s then follows from extensionality.

## Skeleton of the proof

The proof is built bottom-up, one loop level at a time. Each level proves a
spec for the corresponding generated `_loop_n` function, plus an `_eq` flavor
that exposes the result as `∃ out, fn = ok out ∧ ...` so callers can `rw` past
it.

### Naive side (3 loops)

| Lemma | What it proves |
|---|---|
| `matmul_naive_inner_loop_spec_gen/spec/eq` | Innermost k-loop computes `dotPrefix(...inner)` from `acc = dotPrefix(...k_start)`. |
| `matmul_naive_j_loop_spec/eq` | j-loop fills row `i` cells `[j_start, cols)` with their dot products; other positions unchanged. |
| `matmul_naive_i_loop_spec/eq` | i-loop fills the whole matrix. |
| `matmul_naive_matmul_eq` | Top-level matmul: `let i ← rows*cols; let c ← zero_matrix i; matmul_loop0 ...` returns `ok` with the spec. |

### Blocked side (6 loops)

| Lemma | What it proves |
|---|---|
| `matmul_blocked_inner_j_loop_spec/eq` | Innermost j-loop adds one `a_value * b[..]` term to each cell in `[c_row+j_start, c_row+j_end)`. |
| `matmul_blocked_k_loop_spec/eq` | Inner k-loop advances cells `[c_row+jj, c_row+j_end)` from `dotPrefix(...k_start)` to `dotPrefix(...k_end)` for the fixed row `iRow`. |
| `matmul_blocked_i_loop_spec/eq` | i-loop applies the k-loop for each row `i ∈ [i_start, i_end)`, leaving cells outside that band unchanged. |
| `matmul_blocked_jj_loop_spec/eq` | jj-loop walks the column-block axis with `+= 256` increments and `min_usize` clamping; covers `j ∈ [jj_start, cols)`. |
| `matmul_blocked_kk_loop_spec/eq` | kk-loop walks the inner-axis blocks; combines partial sums to reach `dotPrefix(...inner)` for each cell in the active row band. |
| `matmul_blocked_ii_loop_spec/eq` | Outer ii-loop walks the row-block axis. Initial state: zero matrix. Final state: every cell holds its full dot product. |
| `matmul_blocked_matmul_eq` | Top-level: `rows*cols`, `zero_matrix`, then `matmul_loop0`. |

### Combining the two sides

`matmul_equiv` does:

1. Apply `matmul_naive_matmul_eq` to get `outN` with the per-cell spec.
2. Apply `matmul_blocked_matmul_eq` to get `outB` with the same per-cell spec.
3. Show `outN = outB` via `Subtype.ext` → `List.ext_getElem`. For each index
   `idx < rows*cols`, write `idx = (idx/cols)*cols + idx%cols` and use
   `IScalar.eq_of_val_eq` (two `i32`s with equal `.val` are equal) to conclude
   the entries match — both equal `dotPrefix a b inner cols (idx/cols) (idx%cols) inner`.

## What was painful

A few things ate time well beyond the high-level structure:

**Loop invariants for blocked have many components.** The jj/kk/ii loops need
`min ⟨loop_var⟩ ⟨bound⟩` in the invariant because the loop variable can step
past the bound (e.g. `jj` ends at `cols + 256k` for some k, not `cols`). The
typical invariant has six conjuncts — `length`, `start ≤ var`, `var ≤ bound +
256`, "filled" (with `min` cap), "unfilled" (with `min` cap), "rest unchanged"
— and proving each is preserved by the body involves four to six row/column
range arguments per case (touched-row vs other-row × in-block vs out-of-block).

**`step` and anonymous variable names.** `step` (Aeneas's per-let advance
tactic) sometimes auto-introduces variables with names like `i`, `kk1`, `c1`,
but Lean often sees them as `x✝` in the goal. Forcing names with
`step as ⟨name, name_post⟩` was needed in places (e.g. when referencing the
post-increment in the blocked outer loops). When `step` already discharges a
precondition automatically, a follow-up `· scalar_tac` becomes "No goals to be
solved" — easy to mis-place when scaffolding the body case-split.

**`Vec.set` rewriting.** Showing `c.set i x = c` when `c[i]! = x` (used for
the `inner = 0` lemmas) needs `alloc.vec.Vec.set_getElem!_eq` and an explicit
`rw [← h0]` to turn `0#i32` into `c[i]!`. For "set at one index, query at
another" the right tool is `List.getElem_set_of_ne` after unfolding
`alloc.vec.Vec.set` — `simp_all` alone doesn't get there.

**`getElem!` vs `getElem?.getD`.** Several spec hypotheses write
`cAcc.v[idx]!` while step's normal form is `(↑cAcc)[idx]?.getD default`. The
two are definitionally equal but Lean doesn't always see it; bridging needs
`convert ... using N` or `simp [List.getElem!_eq_getElem?_getD]` at the right
spot.

**Bounds derivation gets repetitive.** `i*cols + j < rows*cols` shows up
roughly twenty times across the blocked-side specs. Each time it's the same
two-line proof: `(i+1)*cols ≤ rows*cols` from `Nat.mul_le_mul_right`, expand
`(i+1)*cols = i*cols + cols` with `ring`, finish with `omega`. Factoring this
as a helper would have saved space but each invocation has slightly different
hypotheses.

## What was *not* proved

The unconditional version

```lean
theorem matmul_equiv (..., hShape, hControl) :
    matmul_naive.matmul ... = matmul_blocked.matmul ...
```

(without `MatmulSafe`) would also need a *failure-symmetry* lemma: when some
partial sum overflows, both implementations return `fail Error.integerOverflow`
(possibly at different `(i, j, k)` triples, since their iteration orders
differ, but the error value is the same — both Aeneas translations only fail
through `i32` `mul` / `add` overflow checks under our shape preconditions).

Sketching that proof requires extending every loop spec with a "result is
either `ok x` with the spec, or `fail Error.integerOverflow`" disjunction and
re-doing each case. It would roughly double the file.
