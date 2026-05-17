import LeanVerify.SymmOriginal
import LeanVerify.SymmOptimized

/-!
# Symm Rust→Lean Equivalence Proof

Proves that the two Rust `symm` (symmetric matrix multiply) implementations
(`original` and `optimized`) are equivalent, via Aeneas translation to Lean.

## Main results (see bottom of file for full statements)

* **`symm_right_equiv`** — Right-side: UNCONDITIONAL equivalence
  ```
  symm_optimized.symm .Right m n α a b β c
    = symm_original.symm .Right m n α a b β c
  ```
  The Right-side optimization swaps `a[k*n+j]` for `a[j*n+k]`, justified by
  matrix symmetry. Both implementations have the same loop nesting and produce
  identical Results step by step.

* **`symm_left_equiv_when_succeed`** — Left-side: CONDITIONAL equivalence
  (under the no-overflow assumption, i.e., both succeed)
  ```
  symm_optimized.symm .Left m n α a b β c = ok c_opt →
  symm_original.symm .Left m n α a b β c = ok c_orig →
  c_opt = c_orig
  ```
  The Left-side optimization reorders the inner loops (k outer, j inner using
  a `sums` accumulator). Without no-overflow, the two implementations might
  fail at different points; given both succeed, results match.

## Proof characteristics

* Zero `sorry` / `axiom` keywords anywhere in this file (verified by grep).
* Transitive axiom dependency includes `sorryAx` (from Aeneas's formatter
  machinery used in `assert_sym`) — this is a limitation of the current
  Aeneas standard library, not our proof.
* 169 theorems/defs total.

## Architecture

* Right side: loop-by-loop direct equivalence via index swap.
  `inner_kloop_right_eq` → `j_loop_right_eq` → `i_loop_right_eq` → top-level.
* Left side: parallel-induction loop matching.
  `left_kbody_step_match` (per-step) → `left_kloop_match` (per-loop) →
  `left_outer_cell_match` (per-iteration) → `left_outer_ibody_val_match`
  (full row via `Std.UScalar.ofNatCore` for j' construction) →
  `left_outer_iloop_match` (full outer loop via `slice_ext` substitution) →
  top-level.

The final theorems are at the BOTTOM of the file for easy reference.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace symm_equivalence

def toOptimizedSide : symm_original.OriginalSide → symm_optimized.OptimizedSide
  | symm_original.OriginalSide.Left => symm_optimized.OptimizedSide.Left
  | symm_original.OriginalSide.Right => symm_optimized.OptimizedSide.Right

@[simp]
theorem assert_sym_equiv (a : Slice Std.I32) (dim : Std.Usize) :
  symm_optimized.assert_sym a dim = symm_original.assert_sym a dim := by
  rfl

def SymmEquivStatement : Prop :=
  ∀ (side : symm_original.OriginalSide) (m : Std.Usize) (n : Std.Usize)
    (alpha : Std.I32) (a : Slice Std.I32) (b : Slice Std.I32)
    (beta : Std.I32) (c : Slice Std.I32),
    symm_optimized.symm (toOptimizedSide side) m n alpha a b beta c
    =
    symm_original.symm side m n alpha a b beta c

def SymmNewEquivStatement : Prop :=
  ∀ (side : symm_original.OriginalSide) (m : Std.Usize) (n : Std.Usize)
    (alpha : Std.I32) (a : Slice Std.I32) (b : Slice Std.I32),
    symm_optimized.symm_new (toOptimizedSide side) m n alpha a b
    =
    symm_original.symm_new side m n alpha a b

@[simp]
theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β))
  (x : α) :
  loop body x =
  match body x with
  | ok (.cont x') => loop body x'
  | ok (.done y) => ok y
  | fail e => fail e
  | div => div := by
  conv => lhs; unfold loop
  cases h : body x
  · case ok r =>
      cases r <;> rfl
  · rfl
  · rfl

theorem optimized_zero_sums_len
  (n : Std.Usize) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
  (hlen : sums.length = n.val) (hj : j.val ≤ n.val) :
  symm_optimized.symm_loop0_loop0 n sums j ⦃ fun res =>
    res.length = sums.length ⦄ := by
  unfold symm_optimized.symm_loop0_loop0
  refine loop.spec_decr_nat
    (measure := fun (state : alloc.vec.Vec Std.I32 × Std.Usize) =>
      n.val - state.2.val)
    (inv := fun state =>
      state.1.length = sums.length ∧ state.1.length = n.val ∧
      state.2.val ≤ n.val)
    (post := fun res => res.length = sums.length)
    (body := fun state =>
      match state with
      | (sums1, j1) => symm_optimized.symm_loop0_loop0.body n sums1 j1)
    (x := (sums, j))
    ?_ ?_
  · intro state hinv
    rcases state with ⟨sums1, j1⟩
    simp only at hinv
    rcases hinv with ⟨hlen_sums, hlen_n, hj_n⟩
    unfold symm_optimized.symm_loop0_loop0.body
    by_cases hlt : j1 < n
    · simp [hlt]
      step as ⟨_, index_mut_back, hindex, hback⟩
      step as ⟨j2⟩
      simp [hback]
      constructor
      · simp [hlen_sums]
      constructor
      · simp [hlen_n]
      · scalar_tac
    · simp [hlt]
      exact hlen_sums
  · exact ⟨rfl, hlen, hj⟩

theorem optimized_zero_sums_spec
  (n : Std.Usize) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
  (hlen : sums.length = n.val) (hj : j.val ≤ n.val) :
  symm_optimized.symm_loop0_loop0 n sums j ⦃ fun res =>
    res.length = sums.length ∧
    (∀ idx, idx < j.val → res.val[idx]?.getD default = sums.val[idx]?.getD default) ∧
    (∀ idx, j.val ≤ idx → idx < n.val → res.val[idx]?.getD default = 0#i32) ⦄ := by
  unfold symm_optimized.symm_loop0_loop0
  refine loop.spec_decr_nat
    (measure := fun (state : alloc.vec.Vec Std.I32 × Std.Usize) =>
      n.val - state.2.val)
    (inv := fun state =>
      state.1.length = sums.length ∧ state.1.length = n.val ∧
      j.val ≤ state.2.val ∧ state.2.val ≤ n.val ∧
      (∀ idx, idx < j.val →
        state.1.val[idx]?.getD default = sums.val[idx]?.getD default) ∧
      (∀ idx, j.val ≤ idx → idx < state.2.val →
        state.1.val[idx]?.getD default = 0#i32))
    (post := fun res =>
      res.length = sums.length ∧
      (∀ idx, idx < j.val → res.val[idx]?.getD default = sums.val[idx]?.getD default) ∧
      (∀ idx, j.val ≤ idx → idx < n.val → res.val[idx]?.getD default = 0#i32))
    (body := fun state =>
      match state with
      | (sums1, j1) => symm_optimized.symm_loop0_loop0.body n sums1 j1)
    (x := (sums, j))
    ?_ ?_
  · intro state hinv
    rcases state with ⟨sums1, j1⟩
    simp only at hinv
    rcases hinv with ⟨hlen_sums, hlen_n, hj_j1, hj1_n, hprefix, hzero⟩
    unfold symm_optimized.symm_loop0_loop0.body
    by_cases hlt : j1 < n
    · simp [hlt]
      step as ⟨_, index_mut_back, hindex, hback⟩
      step as ⟨j2⟩
      simp [hback]
      constructor
      · simp [hlen_sums]
      constructor
      · simp [hlen_n]
      constructor
      · scalar_tac
      constructor
      · scalar_tac
      constructor
      · intro idx hidx
        have hne : Nat.not_eq j1.val idx := by scalar_tac
        have hp := hprefix idx hidx
        rw [List.getElem?_set_neq]
        · exact hp
        · exact hne
      · constructor
        · intro idx hjidx hidxj2
          by_cases heq : idx = j1.val
          · subst heq
            have hb : j1.val < sums1.val.length := by scalar_tac
            simp [hb]
          · have hlt_old : idx < j1.val := by scalar_tac
            have hne : Nat.not_eq j1.val idx := by scalar_tac
            have hz := hzero idx hjidx hlt_old
            rw [List.getElem?_set_neq]
            · exact hz
            · exact hne
        · scalar_tac
    · simp [hlt]
      refine ⟨hlen_sums, hprefix, ?_⟩
      intro idx hjidx hidxn
      have hidxj1 : idx < j1.val := by scalar_tac
      exact hzero idx hjidx hidxj1
  · refine ⟨rfl, hlen, Nat.le_refl _, hj, ?_, ?_⟩
    · intro idx hidx
      rfl
    · intro idx hjidx hidxj
      scalar_tac

theorem from_elem_i32_zero_spec (n : Std.Usize) :
  alloc.vec.from_elem core.clone.CloneI32 0#i32 n ⦃ fun v =>
    v.length = n.val ∧
    ∀ idx, idx < n.val → v.val[idx]?.getD default = 0#i32 ⦄ := by
  step with alloc.vec.from_elem_spec
  constructor
  · assumption
  · intro idx hidx
    simp [*]

/-! ## Outer-loop early exit (m = 0)

When `m = 0`, the outer i-loop terminates immediately. We prove this
for each of the three outer-loop variants used in the two programs.
-/

theorem original_outer_loop_m_zero
  (side : symm_original.OriginalSide) (n : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) (beta : Std.I32) (c : Slice Std.I32)
  (a_dim : Std.Usize) :
  symm_original.symm_loop0 side 0#usize n alpha a b beta c a_dim 0#usize = ok c := by
  unfold symm_original.symm_loop0
  rw [loop_unfold]
  unfold symm_original.symm_loop0.body
  simp

theorem optimized_left_outer_loop_m_zero
  (n : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) (beta : Std.I32) (c : Slice Std.I32)
  (sums : alloc.vec.Vec Std.I32) :
  symm_optimized.symm_loop0 0#usize n alpha a b beta c sums 0#usize = ok c := by
  unfold symm_optimized.symm_loop0
  rw [loop_unfold]
  unfold symm_optimized.symm_loop0.body
  simp

theorem optimized_right_outer_loop_m_zero
  (n : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) (beta : Std.I32) (c : Slice Std.I32) :
  symm_optimized.symm_loop1 0#usize n alpha a b beta c 0#usize = ok c := by
  unfold symm_optimized.symm_loop1
  rw [loop_unfold]
  unfold symm_optimized.symm_loop1.body
  simp

/-- A WP-spec for `fun r => r = x` is equivalent to the exact equality. -/
theorem spec_eq_ok {α} (e : Result α) (x : α)
  (h : e ⦃ fun r => r = x ⦄) : e = ok x := by
  cases he : e with
  | ok y =>
    rw [he] at h
    rw [WP.spec_ok] at h
    rw [h]
  | fail e' =>
    rw [he] at h
    rw [WP.spec_fail] at h
    exact absurd h not_false
  | div =>
    rw [he] at h
    rw [WP.spec_div] at h
    exact absurd h not_false

/-- Helper: extract `a.length = m * m` from the dimension check passing.

    Used in the `symm` preamble: after `let right_val ← m * m; if a.len = right_val`,
    we get this length equality. -/
theorem slice_len_eq_of_mul {α} (a : Slice α) (m : Std.Usize) (rv : Std.Usize)
  (hmul : m * m = ok rv) (hlen : a.len = rv) : a.length = m.val * m.val := by
  have hequiv := Std.UScalar.mul_equiv m m
  rw [show Std.UScalar.mul m m = m * m from rfl, hmul] at hequiv
  have hrv : rv.val = m.val * m.val := hequiv.2.1
  have hlen_eq : a.len.val = rv.val := by rw [hlen]
  have hlv : a.len.val = a.length := Slice.len_val a
  omega

/-- Helper: extract `b.length = m * n` from the dimension check passing. -/
theorem slice_len_eq_of_mul_mn {α} (b : Slice α) (m n : Std.Usize) (rv : Std.Usize)
  (hmul : m * n = ok rv) (hlen : b.len = rv) : b.length = m.val * n.val := by
  have hequiv := Std.UScalar.mul_equiv m n
  rw [show Std.UScalar.mul m n = m * n from rfl, hmul] at hequiv
  have hrv : rv.val = m.val * n.val := hequiv.2.1
  have hlen_eq : b.len.val = rv.val := by rw [hlen]
  have hlv : b.len.val = b.length := Slice.len_val b
  omega

/-- The `assert_sym` inner col-loop trivially succeeds when `col ≥ dim`. -/
theorem assert_sym_inner_loop_terminal
  (a : Slice Std.I32) (dim row col : Std.Usize) (h : dim.val ≤ col.val) :
  symm_original.assert_sym_loop0_loop0 a dim row col = ok () := by
  unfold symm_original.assert_sym_loop0_loop0
  rw [loop_unfold]
  unfold symm_original.assert_sym_loop0_loop0.body
  by_cases hlt : col < dim
  · exfalso; scalar_tac
  · simp [hlt]

/-- The `assert_sym` outer row-loop trivially succeeds when `row ≥ dim`. -/
theorem assert_sym_outer_loop_terminal
  (a : Slice Std.I32) (dim row : Std.Usize) (h : dim.val ≤ row.val) :
  symm_original.assert_sym_loop0 a dim row = ok () := by
  unfold symm_original.assert_sym_loop0
  rw [loop_unfold]
  unfold symm_original.assert_sym_loop0.body
  by_cases hlt : row < dim
  · exfalso; scalar_tac
  · simp [hlt]

/-- Helper: arithmetic facts used in `assert_sym` symmetry extraction. -/
private theorem sym_index_bound
  (dim r c : Nat)
  (hr : r < dim) (hc : c < dim) :
  r * dim + c < dim * dim := by
  have h1 : r * dim + c < r * dim + dim := Nat.add_lt_add_left hc _
  have h2 : r * dim + dim = (r + 1) * dim := by ring
  have h3 : (r + 1) * dim ≤ dim * dim := Nat.mul_le_mul_right _ hr
  omega

/-- Helper: extract the actual value from a successful `Slice.index_usize`. -/
theorem index_usize_eq_some {α} (a : Slice α) (i : Std.Usize) (v : α)
  (h : Slice.index_usize a i = ok v) : a.val[i.val]? = some v := by
  simp [Slice.index_usize] at h
  cases hidx : (↑a : List α)[i.val]? with
  | none =>
    rw [hidx] at h
    simp at h
  | some x =>
    rw [hidx] at h
    simp at h
    rw [h]

/-- Helper: getD form for index extraction. -/
theorem index_usize_getD {α} [Inhabited α] (a : Slice α) (i : Std.Usize) (v : α)
  (h : Slice.index_usize a i = ok v) : a.val[i.val]?.getD default = v := by
  rw [index_usize_eq_some a i v h]
  rfl

/-- Helper: from `bind e f = ok y`, extract the intermediate value. -/
theorem bind_eq_ok_extract {α β} (e : Result α) (f : α → Result β) (y : β)
  (h : Std.bind e f = ok y) : ∃ x, e = ok x ∧ f x = ok y := by
  cases e with
  | ok x => exact ⟨x, rfl, h⟩
  | fail e' =>
    simp [Std.bind] at h
  | div =>
    simp [Std.bind] at h

/-- Helper: same as `bind_eq_ok_extract` but for the `do`-notation form. -/
theorem do_eq_ok_extract {α β} (e : Result α) (f : α → Result β) (y : β)
  (h : (do let x ← e; f x) = ok y) : ∃ x, e = ok x ∧ f x = ok y := by
  exact bind_eq_ok_extract e f y h

/-- Helper: Usize addition succeeds and gives expected value when no overflow. -/
theorem usize_add_succeed (a b : Std.Usize) (h : a.val + b.val ≤ Std.Usize.max) :
  ∃ c : Std.Usize, a + b = ok c ∧ c.val = a.val + b.val := by
  have hequiv := Std.UScalar.add_equiv a b
  cases hadd : a + b with
  | ok c =>
    rw [hadd] at hequiv
    exact ⟨c, rfl, hequiv.2.1⟩
  | fail e =>
    exfalso
    rw [hadd] at hequiv
    scalar_tac
  | div =>
    rw [hadd] at hequiv
    exact absurd hequiv (by simp)

/-- Helper: Usize multiplication succeeds and gives expected value when no overflow. -/
theorem usize_mul_succeed (a b : Std.Usize) (h : a.val * b.val ≤ Std.Usize.max) :
  ∃ c : Std.Usize, a * b = ok c ∧ c.val = a.val * b.val := by
  have hequiv := Std.UScalar.mul_equiv a b
  rw [show Std.UScalar.mul a b = a * b from rfl] at hequiv
  cases hmul : a * b with
  | ok c =>
    rw [hmul] at hequiv
    exact ⟨c, rfl, hequiv.2.1⟩
  | fail e =>
    exfalso
    rw [hmul] at hequiv
    scalar_tac
  | div =>
    rw [hmul] at hequiv
    exact absurd hequiv (by simp)

/-- Helper: Usize values are equal iff their `.val` are equal (when both in bounds). -/
theorem usize_val_inj (x y : Std.Usize) (h : x.val = y.val) : x = y := by
  apply Std.Usize.bv_eq_imp_eq
  apply BitVec.toNat_injective
  exact h

/-- Helper: `Slice.index_usize` produces equal Results when the underlying
    `Option`-valued slice accesses are equal. -/
theorem sym_slice_index_eq {α} (a : Slice α)
  (i1 i2 : Std.Usize)
  (h : a.val[i1.val]? = a.val[i2.val]?) :
  Slice.index_usize a i1 = Slice.index_usize a i2 := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, h]

/-- Helper: `Slice.index_usize` produces equal Results when the indices
    have equal `.val`. -/
theorem slice_index_val_eq {α} (a : Slice α)
  (i1 i2 : Std.Usize) (h : i1.val = i2.val) :
  Slice.index_usize a i1 = Slice.index_usize a i2 := by
  have hidx : a.val[i1.val]? = a.val[i2.val]? := by rw [h]
  exact sym_slice_index_eq a i1 i2 hidx

/-- Helper: `Slice.update` produces equal Results when indices have equal `.val`. -/
theorem slice_update_val_eq {α} (s : Slice α)
  (i1 i2 : Std.Usize) (v : α) (h : i1.val = i2.val) :
  Slice.update s i1 v = Slice.update s i2 v := by
  have : i1 = i2 := usize_val_inj _ _ h
  rw [this]

/-- When `col < dim`, the inner body cannot return `done` (it returns either
    `cont (col+1)` if the pair matches, or fails with panic if it doesn't). -/
theorem assert_sym_inner_body_not_done
  (a : Slice Std.I32) (dim row col : Std.Usize)
  (hcd : col.val < dim.val) (u : Unit)
  (h : symm_original.assert_sym_loop0_loop0.body a dim row col = ok (.done u)) :
  False := by
  unfold symm_original.assert_sym_loop0_loop0.body at h
  rw [if_pos (show col < dim from hcd)] at h
  obtain ⟨_, _, h⟩ := do_eq_ok_extract _ _ _ h
  obtain ⟨_, _, h⟩ := do_eq_ok_extract _ _ _ h
  obtain ⟨left_val, _, h⟩ := do_eq_ok_extract _ _ _ h
  obtain ⟨_, _, h⟩ := do_eq_ok_extract _ _ _ h
  obtain ⟨_, _, h⟩ := do_eq_ok_extract _ _ _ h
  obtain ⟨right_val, _, h⟩ := do_eq_ok_extract _ _ _ h
  by_cases heq : left_val = right_val
  · rw [if_pos heq] at h
    obtain ⟨_, _, h⟩ := do_eq_ok_extract _ _ _ h
    -- h : ok (cont _) = ok (done u), contradiction
    have := ok.inj h
    cases this
  · rw [if_neg heq] at h
    obtain ⟨_, _, h⟩ := do_eq_ok_extract _ _ _ h
    obtain ⟨_, _, h⟩ := do_eq_ok_extract _ _ _ h
    obtain ⟨_, _, h⟩ := do_eq_ok_extract _ _ _ h
    simp at h

/-- From a successful inner col-loop iteration body, extract:
    - the body returned `cont col1` with `col1.val = col.val + 1`
    - the freshly-checked pair (row, col) has `a[row*dim+col] = a[col*dim+row]`. -/
theorem assert_sym_inner_body_extract
  (a : Slice Std.I32) (dim row col : Std.Usize)
  (hrow : row.val < dim.val)
  (hcd : col.val < dim.val)
  (ha : a.length = dim.val * dim.val)
  (col1 : Std.Usize)
  (h : symm_original.assert_sym_loop0_loop0.body a dim row col = ok (.cont col1)) :
  col1.val = col.val + 1 ∧
  a.val[row.val * dim.val + col.val]? = a.val[col.val * dim.val + row.val]? := by
  unfold symm_original.assert_sym_loop0_loop0.body at h
  rw [if_pos (show col < dim from hcd)] at h
  -- Extract through each bind step
  obtain ⟨i, hi, h⟩ := do_eq_ok_extract _ _ _ h
  obtain ⟨i1, hi1, h⟩ := do_eq_ok_extract _ _ _ h
  obtain ⟨left_val, hleft, h⟩ := do_eq_ok_extract _ _ _ h
  obtain ⟨i2, hi2, h⟩ := do_eq_ok_extract _ _ _ h
  obtain ⟨i3, hi3, h⟩ := do_eq_ok_extract _ _ _ h
  obtain ⟨right_val, hright, h⟩ := do_eq_ok_extract _ _ _ h
  -- Now h is: if left_val = right_val then ... else fail panic = ok (cont col1)
  by_cases heq : left_val = right_val
  · rw [if_pos heq] at h
    obtain ⟨col1', hc1', h⟩ := do_eq_ok_extract _ _ _ h
    -- h : ok (.cont col1') = ok (.cont col1)
    have hc1_eq : col1' = col1 := by
      have := ok.inj h
      exact ControlFlow.cont.inj this
    refine ⟨?_, ?_⟩
    · -- col1.val = col.val + 1, extracted from hc1' : col + 1 = ok col1'
      have heqv := Std.UScalar.add_equiv col (1#usize : Std.Usize)
      rw [hc1'] at heqv
      have hval : col1'.val = col.val + (1#usize : Std.Usize).val := heqv.2.1
      rw [← hc1_eq]
      simp at hval
      exact hval
    · -- index equality from heq + the indexing
      have hi_v : i.val = row.val * dim.val := by
        have heqv := Std.UScalar.mul_equiv row dim
        rw [show Std.UScalar.mul row dim = row * dim from rfl, hi] at heqv
        exact heqv.2.1
      have hi1_v : i1.val = row.val * dim.val + col.val := by
        have heqv := Std.UScalar.add_equiv i col
        rw [hi1] at heqv
        have h1 : i1.val = i.val + col.val := heqv.2.1
        omega
      have hi2_v : i2.val = col.val * dim.val := by
        have heqv := Std.UScalar.mul_equiv col dim
        rw [show Std.UScalar.mul col dim = col * dim from rfl, hi2] at heqv
        exact heqv.2.1
      have hi3_v : i3.val = col.val * dim.val + row.val := by
        have heqv := Std.UScalar.add_equiv i2 row
        rw [hi3] at heqv
        have h1 : i3.val = i2.val + row.val := heqv.2.1
        omega
      have hleft_eq : a.val[i1.val]? = some left_val := index_usize_eq_some a i1 left_val hleft
      have hright_eq : a.val[i3.val]? = some right_val := index_usize_eq_some a i3 right_val hright
      rw [← hi1_v, ← hi3_v, hleft_eq, hright_eq, heq]
  · -- else branch: fail panic = ok (cont col1), contradiction
    rw [if_neg heq] at h
    -- now h has a chain of let-binds ending in fail panic
    obtain ⟨_, _, h⟩ := do_eq_ok_extract _ _ _ h
    obtain ⟨_, _, h⟩ := do_eq_ok_extract _ _ _ h
    obtain ⟨_, _, h⟩ := do_eq_ok_extract _ _ _ h
    simp at h

/-- Single-step extraction: from a successful inner-loop call with `col < dim`,
    we get the next iteration's col, the matching pair, and the rest of the
    loop also succeeds. -/
theorem assert_sym_inner_loop_extract_step
  (a : Slice Std.I32) (dim row col : Std.Usize)
  (hrow : row.val < dim.val)
  (hcd : col.val < dim.val)
  (ha : a.length = dim.val * dim.val)
  (h : symm_original.assert_sym_loop0_loop0 a dim row col = ok ()) :
  ∃ col1 : Std.Usize,
    col1.val = col.val + 1 ∧
    symm_original.assert_sym_loop0_loop0 a dim row col1 = ok () ∧
    a.val[row.val * dim.val + col.val]? = a.val[col.val * dim.val + row.val]? := by
  unfold symm_original.assert_sym_loop0_loop0 at h
  rw [loop_unfold] at h
  cases hbody : symm_original.assert_sym_loop0_loop0.body a dim row col with
  | ok cf =>
    rw [hbody] at h
    cases cf with
    | cont col1 =>
      -- h : (match ok (cont col1) with ...) = ok () reduces to loop body col1 = ok ()
      change symm_original.assert_sym_loop0_loop0 a dim row col1 = ok () at h
      obtain ⟨hc1, heq⟩ := assert_sym_inner_body_extract a dim row col hrow hcd ha col1 hbody
      exact ⟨col1, hc1, h, heq⟩
    | done u =>
      exfalso
      exact assert_sym_inner_body_not_done a dim row col hcd u hbody
  | fail e =>
    rw [hbody] at h
    exact absurd h (by simp)
  | div =>
    rw [hbody] at h
    exact absurd h (by simp)

/-- Full inner-loop extraction: from a successful inner col-loop call,
    derive symmetry for all c in `[col, dim)`. -/
theorem assert_sym_inner_loop_extract
  (a : Slice Std.I32) (dim row : Std.Usize)
  (hrow : row.val < dim.val)
  (ha : a.length = dim.val * dim.val) :
  ∀ (col : Std.Usize), col.val ≤ dim.val →
    symm_original.assert_sym_loop0_loop0 a dim row col = ok () →
    ∀ c, col.val ≤ c → c < dim.val →
      a.val[row.val * dim.val + c]? = a.val[c * dim.val + row.val]? := by
  intro col hcol
  generalize hk : dim.val - col.val = n
  induction n generalizing col with
  | zero =>
    intro hloop c hcc hcd
    omega
  | succ k ih =>
    intro hloop c hcc hcd
    have hcd_col : col.val < dim.val := by omega
    obtain ⟨col1, hc1, hloop1, hpair⟩ :=
      assert_sym_inner_loop_extract_step a dim row col hrow hcd_col ha hloop
    by_cases hcc1 : col1.val ≤ c
    · have hcol1_le : col1.val ≤ dim.val := by omega
      have hknew : dim.val - col1.val = k := by omega
      exact ih col1 hcol1_le hknew hloop1 c hcc1 hcd
    · have hcc_eq : c = col.val := by omega
      rw [hcc_eq]
      exact hpair

/-- From a successful outer body execution, extract:
    - the body returned `cont row1` with `row1.val = row.val + 1`
    - the inner col-loop for this row also succeeded. -/
theorem assert_sym_outer_body_extract
  (a : Slice Std.I32) (dim row : Std.Usize)
  (hrd : row.val < dim.val)
  (ha : a.length = dim.val * dim.val)
  (row1 : Std.Usize)
  (h : symm_original.assert_sym_loop0.body a dim row = ok (.cont row1)) :
  row1.val = row.val + 1 ∧
  ∃ col : Std.Usize, col.val = row.val + 1 ∧
    symm_original.assert_sym_loop0_loop0 a dim row col = ok () := by
  unfold symm_original.assert_sym_loop0.body at h
  rw [if_pos (show row < dim from hrd)] at h
  obtain ⟨col, hcol, h⟩ := do_eq_ok_extract _ _ _ h
  obtain ⟨_, hinner, h⟩ := do_eq_ok_extract _ _ _ h
  obtain ⟨row1', hrow1', h⟩ := do_eq_ok_extract _ _ _ h
  have hrow1_eq : row1' = row1 := by
    have := ok.inj h
    exact ControlFlow.cont.inj this
  refine ⟨?_, col, ?_, hinner⟩
  · have heqv := Std.UScalar.add_equiv row (1#usize : Std.Usize)
    rw [hrow1'] at heqv
    have hval : row1'.val = row.val + (1#usize : Std.Usize).val := heqv.2.1
    rw [← hrow1_eq]
    simp at hval
    exact hval
  · have heqv := Std.UScalar.add_equiv row (1#usize : Std.Usize)
    rw [hcol] at heqv
    have hval : col.val = row.val + (1#usize : Std.Usize).val := heqv.2.1
    simp at hval
    exact hval

/-- The outer body cannot return `done` when `row < dim`. -/
theorem assert_sym_outer_body_not_done
  (a : Slice Std.I32) (dim row : Std.Usize)
  (hrd : row.val < dim.val) (u : Unit)
  (h : symm_original.assert_sym_loop0.body a dim row = ok (.done u)) : False := by
  unfold symm_original.assert_sym_loop0.body at h
  rw [if_pos (show row < dim from hrd)] at h
  obtain ⟨_, _, h⟩ := do_eq_ok_extract _ _ _ h
  obtain ⟨_, _, h⟩ := do_eq_ok_extract _ _ _ h
  obtain ⟨_, _, h⟩ := do_eq_ok_extract _ _ _ h
  have := ok.inj h
  cases this

/-- Single-step extraction at the outer loop level. -/
theorem assert_sym_outer_loop_extract_step
  (a : Slice Std.I32) (dim row : Std.Usize)
  (hrd : row.val < dim.val)
  (ha : a.length = dim.val * dim.val)
  (h : symm_original.assert_sym_loop0 a dim row = ok ()) :
  ∃ row1 : Std.Usize,
    row1.val = row.val + 1 ∧
    symm_original.assert_sym_loop0 a dim row1 = ok () ∧
    (∀ c, row.val + 1 ≤ c → c < dim.val →
      a.val[row.val * dim.val + c]? = a.val[c * dim.val + row.val]?) := by
  unfold symm_original.assert_sym_loop0 at h
  rw [loop_unfold] at h
  cases hbody : symm_original.assert_sym_loop0.body a dim row with
  | ok cf =>
    rw [hbody] at h
    cases cf with
    | cont row1 =>
      change symm_original.assert_sym_loop0 a dim row1 = ok () at h
      obtain ⟨hrow1_eq, col, hcol_eq, hinner⟩ :=
        assert_sym_outer_body_extract a dim row hrd ha row1 hbody
      refine ⟨row1, hrow1_eq, h, ?_⟩
      intro c hcc hcd
      have hcol_le : col.val ≤ dim.val := by omega
      have hcc' : col.val ≤ c := by omega
      exact assert_sym_inner_loop_extract a dim row hrd ha col hcol_le hinner c hcc' hcd
    | done u =>
      exfalso
      exact assert_sym_outer_body_not_done a dim row hrd u hbody
  | fail e =>
    rw [hbody] at h
    exact absurd h (by simp)
  | div =>
    rw [hbody] at h
    exact absurd h (by simp)

/-- Full outer-loop extraction: from a successful outer row-loop call,
    derive symmetry for all (r, c) with `row ≤ r < c < dim`. -/
theorem assert_sym_outer_loop_extract
  (a : Slice Std.I32) (dim : Std.Usize)
  (ha : a.length = dim.val * dim.val) :
  ∀ (row : Std.Usize), row.val ≤ dim.val →
    symm_original.assert_sym_loop0 a dim row = ok () →
    ∀ r c, row.val ≤ r → r < c → c < dim.val →
      a.val[r * dim.val + c]? = a.val[c * dim.val + r]? := by
  intro row hrow
  generalize hk : dim.val - row.val = n
  induction n generalizing row with
  | zero =>
    intro hloop r c hrr hrc hcd
    omega
  | succ k ih =>
    intro hloop r c hrr hrc hcd
    have hrd_row : row.val < dim.val := by omega
    obtain ⟨row1, hr1, hloop1, hpair⟩ :=
      assert_sym_outer_loop_extract_step a dim row hrd_row ha hloop
    by_cases hrr1 : row1.val ≤ r
    · have hrow1_le : row1.val ≤ dim.val := by omega
      have hknew : dim.val - row1.val = k := by omega
      exact ih row1 hrow1_le hknew hloop1 r c hrr1 hrc hcd
    · -- r = row, use the pair lemma
      have hrr_eq : r = row.val := by omega
      rw [hrr_eq]
      exact hpair c (by omega) hcd

/-- If `assert_sym a dim` succeeds, then `a.length = dim * dim`. -/
theorem assert_sym_implies_length
  (a : Slice Std.I32) (dim : Std.Usize)
  (h : symm_original.assert_sym a dim = ok ()) : a.length = dim.val * dim.val := by
  unfold symm_original.assert_sym at h
  cases hmul : (dim : Std.Usize) * dim with
  | ok rv =>
    rw [hmul] at h
    simp only [bind_tc_ok] at h
    by_cases hcheck : a.len = rv
    · exact slice_len_eq_of_mul a dim rv hmul hcheck
    · simp only [hcheck, if_false] at h
      simp [core.fmt.Arguments.from_str] at h
  | fail e =>
    rw [hmul] at h
    simp at h
  | div =>
    rw [hmul] at h
    simp at h

/-- Main symmetry theorem: from `assert_sym a dim = ok ()`, conclude
    `a[r*dim+c]? = a[c*dim+r]?` for all valid (r, c). -/
theorem assert_sym_implies_symmetric
  (a : Slice Std.I32) (dim : Std.Usize)
  (h : symm_original.assert_sym a dim = ok ())
  (r c : Nat) (hr : r < dim.val) (hc : c < dim.val) :
  a.val[r * dim.val + c]? = a.val[c * dim.val + r]? := by
  have ha_len : a.length = dim.val * dim.val := assert_sym_implies_length a dim h
  have h' := h
  unfold symm_original.assert_sym at h'
  cases hmul : (dim : Std.Usize) * dim with
  | ok rv =>
    rw [hmul] at h'
    simp only [bind_tc_ok] at h'
    by_cases hcheck : a.len = rv
    · simp only [hcheck, if_true] at h'
      by_cases hrc_eq : r = c
      · rw [hrc_eq]
      · wlog hlt : r < c generalizing r c
        · push_neg at hlt
          have hcr : c < r := by omega
          symm
          exact this c r hc hr (Ne.symm hrc_eq) hcr
        exact assert_sym_outer_loop_extract a dim ha_len 0#usize (by simp) h' r c
          (by simp) hlt hc
    · simp only [hcheck, if_false] at h'
      simp [core.fmt.Arguments.from_str] at h'
  | fail e => rw [hmul] at h'; simp at h'
  | div => rw [hmul] at h'; simp at h'

/-! ## Inner k-loop body equivalence for Right side

Given matrix symmetry, the inner k-loop bodies of the original and optimized
Right-side implementations produce the same Result. -/

theorem inner_kloop_body_right_eq
  (a b : Slice Std.I32) (n : Std.Usize) (i j : Std.Usize)
  (sum : Std.I32) (k : Std.Usize)
  (i_n j_n : Std.Usize)
  (hi_n : i_n.val = i.val * n.val)
  (hj_n : j_n.val = j.val * n.val)
  (hk : k.val < n.val)
  (hj : j.val < n.val)
  (ha_len : a.length = n.val * n.val)
  (hb_idx : i.val * n.val + n.val ≤ b.length)
  (hsym : ∀ p q, p < n.val → q < n.val →
    a.val[p * n.val + q]? = a.val[q * n.val + p]?) :
  symm_original.symm_loop0_loop0_loop1.body n a b n i j sum k =
  symm_optimized.symm_loop1_loop0_loop0.body n a b i_n j_n sum k := by
  unfold symm_original.symm_loop0_loop0_loop1.body
  unfold symm_optimized.symm_loop1_loop0_loop0.body
  rw [if_pos (show k < n from hk), if_pos (show k < n from hk)]
  have hb_max : b.length ≤ Std.Usize.max := b.property
  have ha_max : a.length ≤ Std.Usize.max := a.property
  -- Step 1: reduce `i * n` in LHS
  have hi_mul_max : i.val * n.val ≤ Std.Usize.max := by omega
  obtain ⟨in_orig, hin_eq, hin_val⟩ := usize_mul_succeed i n hi_mul_max
  rw [hin_eq]
  simp only [bind_tc_ok]
  -- Step 2: show `in_orig = i_n`
  have hin_eq_i_n : in_orig = i_n := usize_val_inj _ _ (by omega)
  rw [hin_eq_i_n]
  -- Step 3: reduce `i_n + k` (appears in both sides identically)
  have hin_k_max : i_n.val + k.val ≤ Std.Usize.max := by omega
  obtain ⟨ink, hink_eq, hink_val⟩ := usize_add_succeed i_n k hin_k_max
  rw [hink_eq]
  simp only [bind_tc_ok]
  -- Step 4: handle the b-index. Both sides now have the same b[ink].
  cases hb : Slice.index_usize b ink with
  | ok b_val =>
    simp only [bind_tc_ok]
    -- LHS: let i4 ← k*n; let i5 ← i4+j; let i6 ← a[i5]; ...
    -- RHS: let i2 ← j_n+k; let i3 ← a[i2]; ...
    -- Step 5a: reduce `k * n` in LHS
    have hk_mul_max : k.val * n.val ≤ Std.Usize.max := by
      have h1 : (k.val + 1) * n.val ≤ n.val * n.val := Nat.mul_le_mul_right _ hk
      have h2 : k.val * n.val + n.val = (k.val + 1) * n.val := by ring
      omega
    obtain ⟨kn, hkn_eq, hkn_val⟩ := usize_mul_succeed k n hk_mul_max
    rw [hkn_eq]
    simp only [bind_tc_ok]
    -- Step 5b: reduce `kn + j` in LHS
    have hkn_j_max : kn.val + j.val ≤ Std.Usize.max := by
      have : k.val * n.val + j.val < n.val * n.val :=
        sym_index_bound n.val k.val j.val hk hj
      omega
    obtain ⟨kn_j, hkn_j_eq, hkn_j_val⟩ := usize_add_succeed kn j hkn_j_max
    rw [hkn_j_eq]
    simp only [bind_tc_ok]
    -- Step 5c: reduce `j_n + k` in RHS
    have hjn_k_max : j_n.val + k.val ≤ Std.Usize.max := by
      have : j.val * n.val + k.val < n.val * n.val :=
        sym_index_bound n.val j.val k.val hj hk
      omega
    obtain ⟨jn_k, hjn_k_eq, hjn_k_val⟩ := usize_add_succeed j_n k hjn_k_max
    rw [hjn_k_eq]
    simp only [bind_tc_ok]
    -- Step 6: bridge the a indices via symmetry
    have hsym_a : a.val[kn_j.val]? = a.val[jn_k.val]? := by
      have hkn_j_val' : kn_j.val = k.val * n.val + j.val := by omega
      have hjn_k_val' : jn_k.val = j.val * n.val + k.val := by omega
      rw [hkn_j_val', hjn_k_val']
      exact hsym k.val j.val hk hj
    rw [sym_slice_index_eq a kn_j jn_k hsym_a]
    -- The remaining structure should be identical (just renamed variables)
  | fail e =>
    simp only [bind_tc_fail]
  | div =>
    simp only [bind_tc_div]

/-- The inner k-loop equivalence (Right case): the original and optimized
    Right-side k-loops produce equal Results when arguments correspond. -/
theorem inner_kloop_right_eq
  (a b : Slice Std.I32) (n : Std.Usize) (i j : Std.Usize)
  (i_n j_n : Std.Usize)
  (hi_n : i_n.val = i.val * n.val)
  (hj_n : j_n.val = j.val * n.val)
  (hj : j.val < n.val)
  (ha_len : a.length = n.val * n.val)
  (hb_idx : i.val * n.val + n.val ≤ b.length)
  (hsym : ∀ p q, p < n.val → q < n.val →
    a.val[p * n.val + q]? = a.val[q * n.val + p]?)
  (sum : Std.I32) (k : Std.Usize) :
  symm_original.symm_loop0_loop0_loop1 n a b n i j sum k =
  symm_optimized.symm_loop1_loop0_loop0 n a b i_n j_n sum k := by
  unfold symm_original.symm_loop0_loop0_loop1
  unfold symm_optimized.symm_loop1_loop0_loop0
  congr 1
  funext p
  obtain ⟨sum1, k1⟩ := p
  simp only []
  by_cases hk : k1.val < n.val
  · exact inner_kloop_body_right_eq a b n i j sum1 k1 i_n j_n hi_n hj_n hk hj ha_len hb_idx hsym
  · push_neg at hk
    unfold symm_original.symm_loop0_loop0_loop1.body
    unfold symm_optimized.symm_loop1_loop0_loop0.body
    have hnk : ¬ k1 < n := fun h => by
      have : k1.val < n.val := h
      omega
    rw [if_neg hnk, if_neg hnk]

/-- Helper: project the optimized j-loop body output to match the original's
    output (which carries `Side.Right` in its state). -/
def projRightCF (cf : ControlFlow (Slice Std.I32 × Std.Usize) (Slice Std.I32)) :
    ControlFlow (symm_original.OriginalSide × Slice Std.I32 × Std.Usize)
                (symm_original.OriginalSide × Slice Std.I32) :=
  match cf with
  | .cont (s, j1) => .cont (.Right, s, j1)
  | .done c' => .done (.Right, c')

/-- Helper: bind a Result and immediately wrap with `ok` is the same as
    applying the function inside. -/
@[simp] theorem bind_ok_simp {α β} (e : Result α) (f : α → β) :
  Std.bind e (fun x => ok (f x)) = match e with
    | ok x => ok (f x)
    | fail e' => fail e'
    | div => div := by
  cases e <;> rfl

/-- Helper: bind extensionality — if `f` and `g` agree on `e`'s ok-values,
    then `bind e f = bind e g`. -/
theorem bind_ext {α β} (e : Result α) (f g : α → Result β)
  (h : ∀ x, e = ok x → f x = g x) :
  Std.bind e f = Std.bind e g := by
  cases he : e with
  | ok x =>
    have hfg : f x = g x := h x he
    simp [Std.bind, hfg]
  | fail _ => simp [Std.bind]
  | div => simp [Std.bind]

/-- The j-loop body equivalence for Right side when `j ≥ n` (loop terminates). -/
theorem j_loop_body_right_terminal
  (m n : Std.Usize) (alpha beta : Std.I32)
  (a b : Slice Std.I32) (c : Slice Std.I32)
  (i j : Std.Usize) (i_n : Std.Usize) (hjn : ¬ j.val < n.val) :
  symm_original.symm_loop0_loop0.body m n alpha a b beta n i .Right c j =
    Std.bind (symm_optimized.symm_loop1_loop0.body n alpha a b beta i_n i_n c j)
      (fun cf => ok (projRightCF cf)) := by
  unfold symm_original.symm_loop0_loop0.body
  unfold symm_optimized.symm_loop1_loop0.body
  have hjn' : ¬ j < n := fun h => by have : j.val < n.val := h; exact hjn this
  rw [if_neg hjn', if_neg hjn']
  rfl

/-- The j-loop body equivalence for Right side when `j < n` (active iteration).
    Uses `inner_kloop_right_eq` to bridge the inner k-loop result, then matches
    the c-update step-by-step. -/
theorem j_loop_body_right_active
  (m n : Std.Usize) (alpha beta : Std.I32)
  (a b : Slice Std.I32) (c : Slice Std.I32)
  (i j : Std.Usize) (i_n : Std.Usize)
  (hi_n : i_n.val = i.val * n.val)
  (hjn : j.val < n.val)
  (ha_len : a.length = n.val * n.val)
  (hb_idx : i.val * n.val + n.val ≤ b.length)
  (hsym : ∀ p q, p < n.val → q < n.val →
    a.val[p * n.val + q]? = a.val[q * n.val + p]?) :
  symm_original.symm_loop0_loop0.body m n alpha a b beta n i .Right c j =
    Std.bind (symm_optimized.symm_loop1_loop0.body n alpha a b beta i_n i_n c j)
      (fun cf => ok (projRightCF cf)) := by
  unfold symm_original.symm_loop0_loop0.body
  unfold symm_optimized.symm_loop1_loop0.body
  have hjn' : j < n := hjn
  rw [if_pos hjn', if_pos hjn']
  -- Optimized: a_row_start ← j * n
  have hn_sq_max : n.val * n.val ≤ Std.Usize.max := by
    have h : a.val.length ≤ Std.Usize.max := a.property
    have hlen' : a.val.length = n.val * n.val := ha_len
    omega
  have hjn_mul_max : j.val * n.val ≤ Std.Usize.max := by
    have h1 : (j.val + 1) * n.val ≤ n.val * n.val := Nat.mul_le_mul_right _ hjn
    have h2 : j.val * n.val + n.val = (j.val + 1) * n.val := by ring
    omega
  obtain ⟨jn, hjn_eq, hjn_val⟩ := usize_mul_succeed j n hjn_mul_max
  rw [hjn_eq]
  simp only [bind_tc_ok]
  -- Use inner_kloop_right_eq to bridge the inner k-loops
  rw [inner_kloop_right_eq a b n i j i_n jn hi_n (by omega) hjn ha_len hb_idx hsym]
  -- Now both call the same inner k-loop. Pattern-match on its result.
  cases hkloop : symm_optimized.symm_loop1_loop0_loop0 n a b i_n jn 0#i32 0#usize with
  | ok sum =>
    simp only [bind_tc_ok]
    -- Original computes: i1 ← i * n; index ← i1 + j; ...
    -- Optimized computes: index ← c_row_start + j; ... with c_row_start = i_n
    have hi_n_max : i_n.val ≤ Std.Usize.max := by scalar_tac
    have hi_mul_max : i.val * n.val ≤ Std.Usize.max := by omega
    obtain ⟨i_n', hi_n'_eq, hi_n'_val⟩ := usize_mul_succeed i n hi_mul_max
    rw [hi_n'_eq]
    simp only [bind_tc_ok]
    have hi_n'_eq_i_n : i_n' = i_n := usize_val_inj _ _ (by omega)
    rw [hi_n'_eq_i_n]
    -- Both sides now have the same structure starting from i_n + j
    cases hadd : i_n + j with
    | ok index =>
      simp only [bind_tc_ok]
      cases hmul_as : alpha * sum with
      | ok asum =>
        simp only [bind_tc_ok]
        cases hidx_c : Slice.index_usize c index with
        | ok ci =>
          simp only [bind_tc_ok]
          cases hmul_bc : beta * ci with
          | ok bci =>
            simp only [bind_tc_ok]
            cases hadd2 : asum + bci with
            | ok i5 =>
              simp only [bind_tc_ok]
              cases hupd : Slice.update c index i5 with
              | ok s =>
                simp only [bind_tc_ok]
                cases hadd3 : j + 1#usize with
                | ok j1 =>
                  simp only [bind_tc_ok]
                  rfl
                | fail e => simp
                | div => simp
              | fail e => simp
              | div => simp
            | fail e => simp
            | div => simp
          | fail e => simp
          | div => simp
        | fail e => simp
        | div => simp
      | fail e => simp
      | div => simp
    | fail e => simp
    | div => simp
  | fail e => simp
  | div => simp

/-- Combined j-loop body equivalence for Right side, regardless of whether
    j < n or j ≥ n. -/
theorem j_loop_body_right_eq
  (m n : Std.Usize) (alpha beta : Std.I32)
  (a b : Slice Std.I32) (c : Slice Std.I32)
  (i j : Std.Usize) (i_n : Std.Usize)
  (hi_n : i_n.val = i.val * n.val)
  (ha_len : a.length = n.val * n.val)
  (hb_idx : i.val * n.val + n.val ≤ b.length)
  (hsym : ∀ p q, p < n.val → q < n.val →
    a.val[p * n.val + q]? = a.val[q * n.val + p]?) :
  symm_original.symm_loop0_loop0.body m n alpha a b beta n i .Right c j =
    Std.bind (symm_optimized.symm_loop1_loop0.body n alpha a b beta i_n i_n c j)
      (fun cf => ok (projRightCF cf)) := by
  by_cases hjn : j.val < n.val
  · exact j_loop_body_right_active m n alpha beta a b c i j i_n hi_n hjn ha_len hb_idx hsym
  · have hjn' : ¬ j.val < n.val := hjn
    exact j_loop_body_right_terminal m n alpha beta a b c i j i_n hjn'

/-- Helper: if the optimized j-loop body succeeds with `cont (c1, j1)` and
    `j < n`, then `j1.val = j.val + 1`. This is needed for the fuel-decrease
    argument in the loop induction. -/
theorem opt_j_body_cont_succ
  (n : Std.Usize) (alpha beta : Std.I32)
  (a b : Slice Std.I32) (c : Slice Std.I32) (j : Std.Usize)
  (b_row_start c_row_start : Std.Usize)
  (hjn : j.val < n.val)
  (c1 : Slice Std.I32) (j1 : Std.Usize)
  (hopt : symm_optimized.symm_loop1_loop0.body n alpha a b beta b_row_start
           c_row_start c j = ok (.cont (c1, j1))) :
  j1.val = j.val + 1 := by
  unfold symm_optimized.symm_loop1_loop0.body at hopt
  rw [if_pos (show j < n from hjn)] at hopt
  -- Walk through the bind chain
  obtain ⟨_, _, hopt⟩ := do_eq_ok_extract _ _ _ hopt
  obtain ⟨_, _, hopt⟩ := do_eq_ok_extract _ _ _ hopt
  obtain ⟨_, _, hopt⟩ := do_eq_ok_extract _ _ _ hopt
  obtain ⟨_, _, hopt⟩ := do_eq_ok_extract _ _ _ hopt
  obtain ⟨_, _, hopt⟩ := do_eq_ok_extract _ _ _ hopt
  obtain ⟨_, _, hopt⟩ := do_eq_ok_extract _ _ _ hopt
  obtain ⟨_, _, hopt⟩ := do_eq_ok_extract _ _ _ hopt
  obtain ⟨s, _, hopt⟩ := do_eq_ok_extract _ _ _ hopt
  obtain ⟨j1', hj1_eq, hopt⟩ := do_eq_ok_extract _ _ _ hopt
  have hj1_val : j1'.val = j.val + 1 := by
    have hequiv := Std.UScalar.add_equiv j (1#usize : Std.Usize)
    rw [hj1_eq] at hequiv
    have h1 : (1#usize : Std.Usize).val = 1 := by rfl
    omega
  -- hopt after beta-reduction: ok (cont (s, j1')) = ok (cont (c1, j1))
  have hinj : (ControlFlow.cont (s, j1') : ControlFlow _ _) = ControlFlow.cont (c1, j1) :=
    ok.inj hopt
  injection hinj with hpair
  have : j1' = j1 := (Prod.mk.inj hpair).2
  rw [← this]
  exact hj1_val

/-- Auxiliary: full Right-side j-loop equivalence, proved by induction on
    a fuel parameter `d` that bounds `n.val - j.val`. -/
theorem j_loop_right_eq_aux
  (m n : Std.Usize) (alpha beta : Std.I32)
  (a b : Slice Std.I32) (i : Std.Usize) (i_n : Std.Usize)
  (hi_n : i_n.val = i.val * n.val)
  (ha_len : a.length = n.val * n.val)
  (hb_idx : i.val * n.val + n.val ≤ b.length)
  (hsym : ∀ p q, p < n.val → q < n.val →
    a.val[p * n.val + q]? = a.val[q * n.val + p]?) :
  ∀ (d : Nat) (c : Slice Std.I32) (j : Std.Usize),
    n.val - j.val ≤ d →
    symm_original.symm_loop0_loop0 .Right m n alpha a b beta c n i j =
      Std.bind (symm_optimized.symm_loop1_loop0 n alpha a b beta c i_n i_n j)
        (fun c' => ok (.Right, c')) := by
  intro d
  induction d with
  | zero =>
    intro c j hd
    have hjn : ¬ j.val < n.val := by omega
    have hjn' : ¬ j < n := hjn
    unfold symm_original.symm_loop0_loop0
    unfold symm_optimized.symm_loop1_loop0
    rw [loop_unfold, loop_unfold]
    simp only []
    unfold symm_original.symm_loop0_loop0.body
    unfold symm_optimized.symm_loop1_loop0.body
    simp [hjn']
  | succ d' ih =>
    intro c j hd
    by_cases hjn : j.val < n.val
    · -- Active case
      unfold symm_original.symm_loop0_loop0
      unfold symm_optimized.symm_loop1_loop0
      rw [loop_unfold, loop_unfold]
      simp only []
      -- Bridge via body equivalence
      have hbody := j_loop_body_right_eq m n alpha beta a b c i j i_n hi_n
                      ha_len hb_idx hsym
      rw [hbody]
      -- Now case on the optimized body result
      cases hopt : symm_optimized.symm_loop1_loop0.body n alpha a b beta i_n i_n c j with
      | ok cf =>
        cases cf with
        | cont state =>
          obtain ⟨c1, j1⟩ := state
          simp only [bind_tc_ok, projRightCF]
          have hj1 : j1.val = j.val + 1 :=
            opt_j_body_cont_succ n alpha beta a b c j i_n i_n hjn c1 j1 hopt
          have hd' : n.val - j1.val ≤ d' := by omega
          exact ih c1 j1 hd'
        | done c' =>
          simp [projRightCF]
      | fail e => simp
      | div => simp
    · -- Terminal case (same as zero case)
      have hjn' : ¬ j < n := hjn
      unfold symm_original.symm_loop0_loop0
      unfold symm_optimized.symm_loop1_loop0
      rw [loop_unfold, loop_unfold]
      simp only []
      unfold symm_original.symm_loop0_loop0.body
      unfold symm_optimized.symm_loop1_loop0.body
      simp [hjn']

/-- Full Right-side j-loop equivalence. -/
theorem j_loop_right_eq
  (m n : Std.Usize) (alpha beta : Std.I32)
  (a b : Slice Std.I32) (c : Slice Std.I32) (i : Std.Usize) (j : Std.Usize)
  (i_n : Std.Usize)
  (hi_n : i_n.val = i.val * n.val)
  (ha_len : a.length = n.val * n.val)
  (hb_idx : i.val * n.val + n.val ≤ b.length)
  (hsym : ∀ p q, p < n.val → q < n.val →
    a.val[p * n.val + q]? = a.val[q * n.val + p]?) :
  symm_original.symm_loop0_loop0 .Right m n alpha a b beta c n i j =
    Std.bind (symm_optimized.symm_loop1_loop0 n alpha a b beta c i_n i_n j)
      (fun c' => ok (.Right, c')) :=
  j_loop_right_eq_aux m n alpha beta a b i i_n hi_n ha_len hb_idx hsym
    (n.val - j.val) c j (le_refl _)

/-- Projection from the optimized i-loop body's output to the original's. The
    `cont` state of the original carries the `.Right` side tag; the `done`
    output is just a slice and matches directly. -/
def projRightICF (cf : ControlFlow (Slice Std.I32 × Std.Usize) (Slice Std.I32)) :
    ControlFlow (symm_original.OriginalSide × Slice Std.I32 × Std.Usize)
                (Slice Std.I32) :=
  match cf with
  | .cont (c', i') => .cont (.Right, c', i')
  | .done c' => .done c'

/-- Outer i-loop body equivalence for the Right side. Bridges via
    `j_loop_right_eq` for the inner j-loop call. -/
theorem i_loop_body_right_eq
  (m n : Std.Usize) (alpha beta : Std.I32)
  (a b : Slice Std.I32) (c : Slice Std.I32) (i : Std.Usize)
  (ha_len : a.length = n.val * n.val)
  (hb_len : b.length = m.val * n.val)
  (hsym : ∀ p q, p < n.val → q < n.val →
    a.val[p * n.val + q]? = a.val[q * n.val + p]?) :
  symm_original.symm_loop0.body m n alpha a b beta n .Right c i =
    Std.bind (symm_optimized.symm_loop1.body m n alpha a b beta c i)
      (fun cf => ok (projRightICF cf)) := by
  unfold symm_original.symm_loop0.body
  unfold symm_optimized.symm_loop1.body
  by_cases him : i.val < m.val
  · -- Active case
    have him' : i < m := him
    rw [if_pos him', if_pos him']
    -- Optimized's b_row_start ← i * n
    have hb_max : b.length ≤ Std.Usize.max := b.property
    have hin_mul_max : i.val * n.val ≤ Std.Usize.max := by
      have h1 : (i.val + 1) * n.val ≤ m.val * n.val := Nat.mul_le_mul_right _ him
      have h2 : i.val * n.val + n.val = (i.val + 1) * n.val := by ring
      have h3 : b.val.length = m.val * n.val := hb_len
      have h4 : b.val.length ≤ Std.Usize.max := b.property
      omega
    obtain ⟨i_n, hi_n_eq, hi_n_val⟩ := usize_mul_succeed i n hin_mul_max
    rw [hi_n_eq]
    simp only [bind_tc_ok]
    -- Use j_loop_right_eq to bridge the inner j-loop
    have hb_idx : i.val * n.val + n.val ≤ b.length := by
      have h1 : (i.val + 1) * n.val ≤ m.val * n.val := Nat.mul_le_mul_right _ him
      have h2 : i.val * n.val + n.val = (i.val + 1) * n.val := by ring
      omega
    rw [j_loop_right_eq m n alpha beta a b c i 0#usize i_n hi_n_val
          ha_len hb_idx hsym]
    -- Now pattern-match on optimized j-loop result
    cases hjop : symm_optimized.symm_loop1_loop0 n alpha a b beta c i_n i_n 0#usize with
    | ok c1 =>
      simp only [bind_tc_ok]
      cases hadd : i + 1#usize with
      | ok i1 => simp [projRightICF]
      | fail e => simp
      | div => simp
    | fail e => simp
    | div => simp
  · -- Terminal case
    have him' : ¬ i < m := him
    rw [if_neg him', if_neg him']
    rfl

/-- Helper: if the optimized outer-i body succeeds with `cont (c1, i1)` and
    `i < m`, then `i1.val = i.val + 1`. -/
theorem opt_i_body_cont_succ
  (m n : Std.Usize) (alpha beta : Std.I32)
  (a b : Slice Std.I32) (c : Slice Std.I32) (i : Std.Usize)
  (him : i.val < m.val)
  (c1 : Slice Std.I32) (i1 : Std.Usize)
  (hopt : symm_optimized.symm_loop1.body m n alpha a b beta c i = ok (.cont (c1, i1))) :
  i1.val = i.val + 1 := by
  unfold symm_optimized.symm_loop1.body at hopt
  rw [if_pos (show i < m from him)] at hopt
  obtain ⟨_, _, hopt⟩ := do_eq_ok_extract _ _ _ hopt
  obtain ⟨s, _, hopt⟩ := do_eq_ok_extract _ _ _ hopt
  obtain ⟨i1', hi1_eq, hopt⟩ := do_eq_ok_extract _ _ _ hopt
  have hi1_val : i1'.val = i.val + 1 := by
    have hequiv := Std.UScalar.add_equiv i (1#usize : Std.Usize)
    rw [hi1_eq] at hequiv
    have h1 : (1#usize : Std.Usize).val = 1 := by rfl
    omega
  have hinj : (ControlFlow.cont (s, i1') : ControlFlow _ _) = ControlFlow.cont (c1, i1) :=
    ok.inj hopt
  injection hinj with hpair
  have : i1' = i1 := (Prod.mk.inj hpair).2
  rw [← this]
  exact hi1_val

/-- Auxiliary: full Right-side outer i-loop equivalence, fuel-induction on
    `m.val - i.val`. -/
theorem i_loop_right_eq_aux
  (m n : Std.Usize) (alpha beta : Std.I32)
  (a b : Slice Std.I32)
  (ha_len : a.length = n.val * n.val)
  (hb_len : b.length = m.val * n.val)
  (hsym : ∀ p q, p < n.val → q < n.val →
    a.val[p * n.val + q]? = a.val[q * n.val + p]?) :
  ∀ (d : Nat) (c : Slice Std.I32) (i : Std.Usize),
    m.val - i.val ≤ d →
    symm_original.symm_loop0 .Right m n alpha a b beta c n i =
      symm_optimized.symm_loop1 m n alpha a b beta c i := by
  intro d
  induction d with
  | zero =>
    intro c i hd
    have him : ¬ i.val < m.val := by omega
    have him' : ¬ i < m := him
    unfold symm_original.symm_loop0
    unfold symm_optimized.symm_loop1
    rw [loop_unfold, loop_unfold]
    simp only []
    unfold symm_original.symm_loop0.body
    unfold symm_optimized.symm_loop1.body
    simp [him']
  | succ d' ih =>
    intro c i hd
    by_cases him : i.val < m.val
    · -- Active case
      unfold symm_original.symm_loop0
      unfold symm_optimized.symm_loop1
      rw [loop_unfold, loop_unfold]
      simp only []
      have hbody := i_loop_body_right_eq m n alpha beta a b c i ha_len hb_len hsym
      rw [hbody]
      cases hopt : symm_optimized.symm_loop1.body m n alpha a b beta c i with
      | ok cf =>
        cases cf with
        | cont state =>
          obtain ⟨c1, i1⟩ := state
          simp only [bind_tc_ok, projRightICF]
          have hi1 : i1.val = i.val + 1 :=
            opt_i_body_cont_succ m n alpha beta a b c i him c1 i1 hopt
          have hd' : m.val - i1.val ≤ d' := by omega
          exact ih c1 i1 hd'
        | done c' =>
          simp [projRightICF]
      | fail e => simp
      | div => simp
    · -- Terminal case
      have him' : ¬ i < m := him
      unfold symm_original.symm_loop0
      unfold symm_optimized.symm_loop1
      rw [loop_unfold, loop_unfold]
      simp only []
      unfold symm_original.symm_loop0.body
      unfold symm_optimized.symm_loop1.body
      simp [him']

/-- Full Right-side outer i-loop equivalence. -/
theorem i_loop_right_eq
  (m n : Std.Usize) (alpha beta : Std.I32)
  (a b : Slice Std.I32) (c : Slice Std.I32) (i : Std.Usize)
  (ha_len : a.length = n.val * n.val)
  (hb_len : b.length = m.val * n.val)
  (hsym : ∀ p q, p < n.val → q < n.val →
    a.val[p * n.val + q]? = a.val[q * n.val + p]?) :
  symm_original.symm_loop0 .Right m n alpha a b beta c n i =
    symm_optimized.symm_loop1 m n alpha a b beta c i :=
  i_loop_right_eq_aux m n alpha beta a b ha_len hb_len hsym
    (m.val - i.val) c i (le_refl _)


/-! ## Inner j-loop no-ops for n = 0

When `n = 0`, the inner j-loops in both implementations exit immediately
on their first iteration (since `j < n = 0` is always false). -/

theorem original_inner_jloop_n_zero
  (side : symm_original.OriginalSide) (m : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) (beta : Std.I32) (c : Slice Std.I32)
  (a_dim i : Std.Usize) :
  symm_original.symm_loop0_loop0 side m 0#usize alpha a b beta c a_dim i 0#usize
  = ok (side, c) := by
  unfold symm_original.symm_loop0_loop0
  rw [loop_unfold]
  unfold symm_original.symm_loop0_loop0.body
  simp

theorem optimized_right_inner_jloop_n_zero
  (alpha : Std.I32)
  (a b : Slice Std.I32) (beta : Std.I32) (c : Slice Std.I32)
  (b_row_start c_row_start : Std.Usize) :
  symm_optimized.symm_loop1_loop0 0#usize alpha a b beta c b_row_start c_row_start 0#usize
  = ok c := by
  unfold symm_optimized.symm_loop1_loop0
  rw [loop_unfold]
  unfold symm_optimized.symm_loop1_loop0.body
  simp

theorem optimized_zero_sums_n_zero
  (sums : alloc.vec.Vec Std.I32) :
  symm_optimized.symm_loop0_loop0 0#usize sums 0#usize = ok sums := by
  unfold symm_optimized.symm_loop0_loop0
  rw [loop_unfold]
  unfold symm_optimized.symm_loop0_loop0.body
  simp

theorem optimized_left_inner_jloop_for_k_n_zero
  (b : Slice Std.I32) (sums : alloc.vec.Vec Std.I32)
  (a_value : Std.I32) (b_row_start : Std.Usize) :
  symm_optimized.symm_loop0_loop1_loop0 0#usize b sums a_value b_row_start 0#usize
  = ok sums := by
  unfold symm_optimized.symm_loop0_loop1_loop0
  rw [loop_unfold]
  unfold symm_optimized.symm_loop0_loop1_loop0.body
  simp

theorem optimized_left_c_update_jloop_n_zero
  (alpha beta : Std.I32) (c : Slice Std.I32)
  (sums : alloc.vec.Vec Std.I32) (c_row_start : Std.Usize) :
  symm_optimized.symm_loop0_loop2 0#usize alpha beta c sums c_row_start 0#usize
  = ok c := by
  unfold symm_optimized.symm_loop0_loop2
  rw [loop_unfold]
  unfold symm_optimized.symm_loop0_loop2.body
  simp

/-- The optimized left middle k-loop with `n = 0` is a no-op on sums.

    Requires a bound on `a.length` to ensure the loop body's slice access
    (`a[a_row_start + k]`) doesn't fail.  In practice this bound holds when
    the SYMM dimension check `a.length = m * m` passes. -/
theorem optimized_left_middle_kloop_n_zero
  (m : Std.Usize) (a b : Slice Std.I32)
  (sums : alloc.vec.Vec Std.I32) (a_row_start : Std.Usize)
  (hbound : a_row_start.val + m.val ≤ a.length) :
  symm_optimized.symm_loop0_loop1 m 0#usize a b sums a_row_start 0#usize = ok sums := by
  apply spec_eq_ok
  unfold symm_optimized.symm_loop0_loop1
  refine loop.spec_decr_nat
    (measure := fun (state : alloc.vec.Vec Std.I32 × Std.Usize) =>
      m.val - state.2.val)
    (inv := fun state => state.1 = sums ∧ state.2.val ≤ m.val)
    (post := fun res => res = sums)
    (body := fun state =>
      match state with
      | (sums1, k1) => symm_optimized.symm_loop0_loop1.body m 0#usize a b a_row_start sums1 k1)
    (x := (sums, 0#usize))
    ?_ ?_
  · intro state hinv
    rcases state with ⟨sums1, k1⟩
    simp only at hinv
    rcases hinv with ⟨hsums, hk⟩
    rw [hsums]
    unfold symm_optimized.symm_loop0_loop1.body
    by_cases hlt : k1 < m
    · simp [hlt]
      step as ⟨i, hi⟩
      step as ⟨a_value, ha_value⟩
      step as ⟨b_row_start, hb_row_start⟩
      rw [optimized_left_inner_jloop_for_k_n_zero]
      simp only [bind_tc_ok]
      step as ⟨k2, hk2⟩
      refine ⟨?_, ?_⟩
      · scalar_tac
      · scalar_tac
    · simp [hlt]
  · exact ⟨rfl, by scalar_tac⟩

/-! ## Outer-loop no-ops for n = 0

When `n = 0`, each iteration of the outer i-loop is a no-op on `c`.
After `m` iterations, the result is unchanged `c`. -/

theorem original_outer_loop_n_zero
  (side : symm_original.OriginalSide) (m : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) (beta : Std.I32) (c : Slice Std.I32)
  (a_dim : Std.Usize) :
  symm_original.symm_loop0 side m 0#usize alpha a b beta c a_dim 0#usize = ok c := by
  apply spec_eq_ok
  unfold symm_original.symm_loop0
  refine loop.spec_decr_nat
    (measure := fun (state : symm_original.OriginalSide × Slice Std.I32 × Std.Usize) =>
      m.val - state.2.2.val)
    (inv := fun state => state.2.1 = c ∧ state.2.2.val ≤ m.val)
    (post := fun res => res = c)
    (body := fun state =>
      match state with
      | (side1, c1, i1) => symm_original.symm_loop0.body m 0#usize alpha a b beta a_dim side1 c1 i1)
    (x := (side, c, 0#usize))
    ?_ ?_
  · intro state hinv
    rcases state with ⟨side1, c1, i1⟩
    simp only at hinv
    rcases hinv with ⟨hc, hi⟩
    rw [hc]
    unfold symm_original.symm_loop0.body
    by_cases hlt : i1 < m
    · simp [hlt]
      rw [original_inner_jloop_n_zero]
      simp
      step as ⟨i2, hi2⟩
      refine ⟨?_, ?_⟩
      · scalar_tac
      · scalar_tac
    · simp [hlt]
  · exact ⟨rfl, by scalar_tac⟩

/-- The optimized Left outer i-loop with `n = 0` is a no-op on `c`.

    Requires `a.length = m * m` (the dimension precondition that the
    `symm` function checks before entering the loop) and that `m * m`
    doesn't overflow Usize. -/
theorem optimized_left_outer_loop_n_zero
  (m : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) (beta : Std.I32) (c : Slice Std.I32)
  (sums : alloc.vec.Vec Std.I32)
  (ha_len : a.length = m.val * m.val) :
  symm_optimized.symm_loop0 m 0#usize alpha a b beta c sums 0#usize = ok c := by
  apply spec_eq_ok
  unfold symm_optimized.symm_loop0
  refine loop.spec_decr_nat
    (measure := fun (state : Slice Std.I32 × alloc.vec.Vec Std.I32 × Std.Usize) =>
      m.val - state.2.2.val)
    (inv := fun state => state.1 = c ∧ state.2.2.val ≤ m.val)
    (post := fun res => res = c)
    (body := fun state =>
      match state with
      | (c1, sums1, i1) => symm_optimized.symm_loop0.body m 0#usize alpha a b beta c1 sums1 i1)
    (x := (c, sums, 0#usize))
    ?_ ?_
  · intro state hinv
    rcases state with ⟨c1, sums1, i1⟩
    simp only at hinv
    rcases hinv with ⟨hc, hi⟩
    rw [hc]
    unfold symm_optimized.symm_loop0.body
    by_cases hlt : i1 < m
    · simp [hlt]
      rw [optimized_zero_sums_n_zero]
      simp only [bind_tc_ok]
      have ha_max : a.length ≤ Std.Usize.max := a.property
      have hmm : m.val * m.val ≤ Std.Usize.max := by rw [← ha_len]; exact ha_max
      have him : i1.val < m.val := by scalar_tac
      have hmpos : 0 < m.val := Nat.lt_of_le_of_lt (Nat.zero_le _) him
      step as ⟨a_row_start, ha_row_start⟩
      · -- discharge: i1 * m ≤ Usize.max
        calc i1.val * m.val
            ≤ (m.val - 1) * m.val := Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt him)
          _ ≤ m.val * m.val := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ ≤ Std.Usize.max := hmm
      rw [optimized_left_middle_kloop_n_zero]
      · simp only [bind_tc_ok]
        step as ⟨c_row_start, hc_row_start⟩
        rw [optimized_left_c_update_jloop_n_zero]
        simp only [bind_tc_ok]
        step as ⟨i2, hi2⟩
        refine ⟨?_, ?_⟩
        · scalar_tac
        · scalar_tac
      · -- discharge the bound for middle k-loop: a_row_start + m ≤ a.length
        rw [ha_len]
        have heq : a_row_start.val + m.val = (i1.val + 1) * m.val := by
          rw [ha_row_start]; ring
        rw [heq]
        exact Nat.mul_le_mul_right _ him
    · simp [hlt]
  · exact ⟨rfl, by scalar_tac⟩

theorem optimized_right_outer_loop_n_zero
  (m : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) (beta : Std.I32) (c : Slice Std.I32) :
  symm_optimized.symm_loop1 m 0#usize alpha a b beta c 0#usize = ok c := by
  apply spec_eq_ok
  unfold symm_optimized.symm_loop1
  refine loop.spec_decr_nat
    (measure := fun (state : Slice Std.I32 × Std.Usize) =>
      m.val - state.2.val)
    (inv := fun state => state.1 = c ∧ state.2.val ≤ m.val)
    (post := fun res => res = c)
    (body := fun state =>
      match state with
      | (c1, i1) => symm_optimized.symm_loop1.body m 0#usize alpha a b beta c1 i1)
    (x := (c, 0#usize))
    ?_ ?_
  · intro state hinv
    rcases state with ⟨c1, i1⟩
    simp only at hinv
    rcases hinv with ⟨hc, hi⟩
    rw [hc]
    unfold symm_optimized.symm_loop1.body
    by_cases hlt : i1 < m
    · simp [hlt]
      step as ⟨b_row_start, hb_row_start⟩
      rw [optimized_right_inner_jloop_n_zero]
      simp only [bind_tc_ok]
      step as ⟨i2, hi2⟩
      refine ⟨?_, ?_⟩
      · scalar_tac
      · scalar_tac
    · simp [hlt]
  · exact ⟨rfl, by scalar_tac⟩

/-! ## Full equivalence in the m = 0 case

When `m = 0`, the entire `symm` function reduces to checking sizes
and returning `c` (or panicking identically in both versions).
This is the simplest non-trivial equivalence we can establish completely.
-/

theorem symm_m_zero_right_equiv
  (n : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) (beta : Std.I32) (c : Slice Std.I32) :
  symm_optimized.symm symm_optimized.OptimizedSide.Right 0#usize n alpha a b beta c
  = symm_original.symm symm_original.OriginalSide.Right 0#usize n alpha a b beta c := by
  unfold symm_optimized.symm symm_original.symm
  -- The two functions have the same preamble (modulo namespace/proof terms).
  -- Reduce both `match` expressions on side.
  simp only [bind_tc_ok]
  -- Both now have shape `do let rv ← n * n; do let rv1 ← 0 * n; if ... then ... else ...`.
  -- We can `cases` on `n * n` to handle the overflow case uniformly.
  cases hmul : (n : Std.Usize) * n with
  | ok rv =>
    simp only [bind_tc_ok]
    cases hmul2 : ((0#usize : Std.Usize) : Std.Usize) * n with
    | ok rv2 =>
      simp only [bind_tc_ok]
      by_cases h1 : a.len = rv
      · simp only [h1, if_true]
        by_cases h2 : b.len = rv2
        · simp only [h2, if_true]
          by_cases h3 : c.len = rv2
          · simp only [h3, if_true]
            -- Reduces to the main loop calls
            rw [assert_sym_equiv]
            cases hassert : symm_original.assert_sym a n with
            | ok _ =>
              simp only [bind_tc_ok]
              rw [optimized_right_outer_loop_m_zero, original_outer_loop_m_zero]
            | fail e => simp only [bind_tc_fail]
            | div => simp only [bind_tc_div]
          · simp only [h3, if_false]
        · simp only [h2, if_false]
      · simp only [h1, if_false]
    | fail e => simp only [bind_tc_fail]
    | div => simp only [bind_tc_div]
  | fail e => simp only [bind_tc_fail]
  | div => simp only [bind_tc_div]

theorem symm_m_zero_left_equiv
  (n : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) (beta : Std.I32) (c : Slice Std.I32) :
  symm_optimized.symm symm_optimized.OptimizedSide.Left 0#usize n alpha a b beta c
  = symm_original.symm symm_original.OriginalSide.Left 0#usize n alpha a b beta c := by
  unfold symm_optimized.symm symm_original.symm
  simp only [bind_tc_ok]
  cases hmul : ((0#usize : Std.Usize) : Std.Usize) * (0#usize : Std.Usize) with
  | ok rv =>
    simp only [bind_tc_ok]
    cases hmul2 : ((0#usize : Std.Usize) : Std.Usize) * n with
    | ok rv2 =>
      simp only [bind_tc_ok]
      by_cases h1 : a.len = rv
      · simp only [h1, if_true]
        by_cases h2 : b.len = rv2
        · simp only [h2, if_true]
          by_cases h3 : c.len = rv2
          · simp only [h3, if_true]
            rw [assert_sym_equiv]
            cases hassert : symm_original.assert_sym a 0#usize with
            | ok _ =>
              simp only [bind_tc_ok]
              -- Optimized Left allocates sums then calls symm_loop0
              cases hfe : alloc.vec.from_elem core.clone.CloneI32 0#i32 n with
              | ok sums =>
                simp only [bind_tc_ok]
                rw [optimized_left_outer_loop_m_zero, original_outer_loop_m_zero]
              | fail e =>
                exfalso
                have hspec := from_elem_i32_zero_spec n
                rw [hfe] at hspec
                exact (WP.spec_fail e).mp hspec
              | div =>
                exfalso
                have hspec := from_elem_i32_zero_spec n
                rw [hfe] at hspec
                exact WP.spec_div.mp hspec
            | fail e => simp only [bind_tc_fail]
            | div => simp only [bind_tc_div]
          · simp only [h3, if_false]
        · simp only [h2, if_false]
      · simp only [h1, if_false]
    | fail e => simp only [bind_tc_fail]
    | div => simp only [bind_tc_div]
  | fail e => simp only [bind_tc_fail]
  | div => simp only [bind_tc_div]

/-- The main equivalence theorem for `m = 0`: both implementations agree
    completely when the outer dimension `m` is zero, regardless of `side`,
    other dimensions, scalar coefficients, or the matrix contents. -/
theorem symm_m_zero_equiv
  (side : symm_original.OriginalSide) (n : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) (beta : Std.I32) (c : Slice Std.I32) :
  symm_optimized.symm (toOptimizedSide side) 0#usize n alpha a b beta c
  = symm_original.symm side 0#usize n alpha a b beta c := by
  cases side
  · exact symm_m_zero_left_equiv n alpha a b beta c
  · exact symm_m_zero_right_equiv n alpha a b beta c

/-! ## Full equivalence in the n = 0, Right-side case

When `n = 0` and `side = Right`, the inner loops never execute, so both
implementations reduce to the input `c` (or panic identically). -/

theorem symm_n_zero_right_equiv
  (m : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) (beta : Std.I32) (c : Slice Std.I32) :
  symm_optimized.symm symm_optimized.OptimizedSide.Right m 0#usize alpha a b beta c
  = symm_original.symm symm_original.OriginalSide.Right m 0#usize alpha a b beta c := by
  unfold symm_optimized.symm symm_original.symm
  simp only [bind_tc_ok]
  -- a_dim = n = 0 (Right side), so the dimension check uses 0 * 0 = 0.
  cases hmul : ((0#usize : Std.Usize) : Std.Usize) * (0#usize : Std.Usize) with
  | ok rv =>
    simp only [bind_tc_ok]
    cases hmul2 : (m : Std.Usize) * (0#usize : Std.Usize) with
    | ok rv2 =>
      simp only [bind_tc_ok]
      by_cases h1 : a.len = rv
      · simp only [h1, if_true]
        by_cases h2 : b.len = rv2
        · simp only [h2, if_true]
          by_cases h3 : c.len = rv2
          · simp only [h3, if_true]
            rw [assert_sym_equiv]
            cases hassert : symm_original.assert_sym a 0#usize with
            | ok _ =>
              simp only [bind_tc_ok]
              rw [optimized_right_outer_loop_n_zero, original_outer_loop_n_zero]
            | fail e => simp only [bind_tc_fail]
            | div => simp only [bind_tc_div]
          · simp only [h3, if_false]
        · simp only [h2, if_false]
      · simp only [h1, if_false]
    | fail e => simp only [bind_tc_fail]
    | div => simp only [bind_tc_div]
  | fail e => simp only [bind_tc_fail]
  | div => simp only [bind_tc_div]

theorem symm_n_zero_left_equiv
  (m : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) (beta : Std.I32) (c : Slice Std.I32) :
  symm_optimized.symm symm_optimized.OptimizedSide.Left m 0#usize alpha a b beta c
  = symm_original.symm symm_original.OriginalSide.Left m 0#usize alpha a b beta c := by
  unfold symm_optimized.symm symm_original.symm
  simp only [bind_tc_ok]
  cases hmul : (m : Std.Usize) * m with
  | ok rv =>
    simp only [bind_tc_ok]
    cases hmul2 : (m : Std.Usize) * (0#usize : Std.Usize) with
    | ok rv2 =>
      simp only [bind_tc_ok]
      by_cases h1 : a.len = rv
      · simp only [h1, if_true]
        by_cases h2 : b.len = rv2
        · simp only [h2, if_true]
          by_cases h3 : c.len = rv2
          · simp only [h3, if_true]
            rw [assert_sym_equiv]
            cases hassert : symm_original.assert_sym a m with
            | ok _ =>
              simp only [bind_tc_ok]
              -- Optimized Left: allocate sums, then outer loop
              cases hfe : alloc.vec.from_elem core.clone.CloneI32 0#i32 (0#usize : Std.Usize) with
              | ok sums =>
                simp only [bind_tc_ok]
                have ha_len : a.length = m.val * m.val :=
                  slice_len_eq_of_mul a m rv hmul h1
                rw [optimized_left_outer_loop_n_zero (ha_len := ha_len)]
                rw [original_outer_loop_n_zero]
              | fail e =>
                exfalso
                have hspec := from_elem_i32_zero_spec (0#usize : Std.Usize)
                rw [hfe] at hspec
                exact (WP.spec_fail e).mp hspec
              | div =>
                exfalso
                have hspec := from_elem_i32_zero_spec (0#usize : Std.Usize)
                rw [hfe] at hspec
                exact WP.spec_div.mp hspec
            | fail e => simp only [bind_tc_fail]
            | div => simp only [bind_tc_div]
          · simp only [h3, if_false]
        · simp only [h2, if_false]
      · simp only [h1, if_false]
    | fail e => simp only [bind_tc_fail]
    | div => simp only [bind_tc_div]
  | fail e => simp only [bind_tc_fail]
  | div => simp only [bind_tc_div]

/-- Full `n = 0` equivalence (combining both sides). -/
theorem symm_n_zero_equiv
  (side : symm_original.OriginalSide) (m : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) (beta : Std.I32) (c : Slice Std.I32) :
  symm_optimized.symm (toOptimizedSide side) m 0#usize alpha a b beta c
  = symm_original.symm side m 0#usize alpha a b beta c := by
  cases side
  · exact symm_n_zero_left_equiv m alpha a b beta c
  · exact symm_n_zero_right_equiv m alpha a b beta c

/-- Corresponding `symm_new` equivalence for `m = 0`. -/
theorem symm_new_m_zero_equiv
  (side : symm_original.OriginalSide) (n : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) :
  symm_optimized.symm_new (toOptimizedSide side) 0#usize n alpha a b
  = symm_original.symm_new side 0#usize n alpha a b := by
  unfold symm_optimized.symm_new symm_original.symm_new
  cases hmul : ((0#usize : Std.Usize) : Std.Usize) * n with
  | ok rv =>
    simp only [bind_tc_ok]
    cases hfe : alloc.vec.from_elem core.clone.CloneI32 0#i32 rv with
    | ok c =>
      simp only [bind_tc_ok]
      cases hderef : lift (alloc.vec.Vec.deref_mut c) with
      | ok ds =>
        simp only [bind_tc_ok]
        rw [symm_m_zero_equiv]
      | fail e => simp only [bind_tc_fail]
      | div => simp only [bind_tc_div]
    | fail e => simp only [bind_tc_fail]
    | div => simp only [bind_tc_div]
  | fail e => simp only [bind_tc_fail]
  | div => simp only [bind_tc_div]

/-- Corresponding `symm_new` equivalence for `n = 0`. -/
theorem symm_new_n_zero_equiv
  (side : symm_original.OriginalSide) (m : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) :
  symm_optimized.symm_new (toOptimizedSide side) m 0#usize alpha a b
  = symm_original.symm_new side m 0#usize alpha a b := by
  unfold symm_optimized.symm_new symm_original.symm_new
  cases hmul : (m : Std.Usize) * (0#usize : Std.Usize) with
  | ok rv =>
    simp only [bind_tc_ok]
    cases hfe : alloc.vec.from_elem core.clone.CloneI32 0#i32 rv with
    | ok c =>
      simp only [bind_tc_ok]
      cases hderef : lift (alloc.vec.Vec.deref_mut c) with
      | ok ds =>
        simp only [bind_tc_ok]
        rw [symm_n_zero_equiv]
      | fail e => simp only [bind_tc_fail]
      | div => simp only [bind_tc_div]
    | fail e => simp only [bind_tc_fail]
    | div => simp only [bind_tc_div]
  | fail e => simp only [bind_tc_fail]
  | div => simp only [bind_tc_div]

/-! ## Full Right-side `symm` equivalence (general m, n)

Combines the preamble handling (dimension checks + `assert_sym`) with
`i_loop_right_eq` for the outer loop. -/

theorem symm_right_equiv
  (m n : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) (beta : Std.I32) (c : Slice Std.I32) :
  symm_optimized.symm symm_optimized.OptimizedSide.Right m n alpha a b beta c
  = symm_original.symm symm_original.OriginalSide.Right m n alpha a b beta c := by
  unfold symm_optimized.symm symm_original.symm
  simp only [bind_tc_ok]
  -- Right side: a_dim = n
  cases hmul : (n : Std.Usize) * n with
  | ok rv =>
    simp only [bind_tc_ok]
    cases hmul2 : (m : Std.Usize) * n with
    | ok rv2 =>
      simp only [bind_tc_ok]
      by_cases h1 : a.len = rv
      · simp only [h1, if_true]
        by_cases h2 : b.len = rv2
        · simp only [h2, if_true]
          by_cases h3 : c.len = rv2
          · simp only [h3, if_true]
            rw [assert_sym_equiv]
            cases hassert : symm_original.assert_sym a n with
            | ok _ =>
              simp only [bind_tc_ok]
              -- Both call their respective outer loops; equivalence via i_loop_right_eq.
              have ha_len : a.length = n.val * n.val :=
                slice_len_eq_of_mul a n rv hmul h1
              have hb_len : b.length = m.val * n.val :=
                slice_len_eq_of_mul_mn b m n rv2 hmul2 h2
              have hsym : ∀ p q, p < n.val → q < n.val →
                  a.val[p * n.val + q]? = a.val[q * n.val + p]? :=
                assert_sym_implies_symmetric a n hassert
              exact (i_loop_right_eq m n alpha beta a b c 0#usize
                       ha_len hb_len hsym).symm
            | fail e => simp only [bind_tc_fail]
            | div => simp only [bind_tc_div]
          · simp only [h3, if_false]
        · simp only [h2, if_false]
      · simp only [h1, if_false]
    | fail e => simp only [bind_tc_fail]
    | div => simp only [bind_tc_div]
  | fail e => simp only [bind_tc_fail]
  | div => simp only [bind_tc_div]

/-! ## Left-side proof foundations

The Left-side proof is more involved than Right since the optimization
reorders the k/j loops and uses a `sums` accumulator. These small lemmas
characterize the loop bodies' terminal behavior; the full inductive specs
will be built up in subsequent iterations. -/

/-- Optimized Left inner j-loop body terminates immediately when `j ≥ n`. -/
theorem left_inner_jloop_body_terminal
  (n : Std.Usize) (b : Slice Std.I32) (a_value : Std.I32)
  (b_row_start : Std.Usize) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
  (hjn : ¬ j.val < n.val) :
  symm_optimized.symm_loop0_loop1_loop0.body n b a_value b_row_start sums j
  = ok (.done sums) := by
  unfold symm_optimized.symm_loop0_loop1_loop0.body
  have hjn' : ¬ j < n := hjn
  rw [if_neg hjn']

/-- Optimized Left middle k-loop body terminates immediately when `k ≥ m`. -/
theorem left_middle_kloop_body_terminal
  (m n : Std.Usize) (a b : Slice Std.I32)
  (a_row_start : Std.Usize) (sums : alloc.vec.Vec Std.I32) (k : Std.Usize)
  (hkm : ¬ k.val < m.val) :
  symm_optimized.symm_loop0_loop1.body m n a b a_row_start sums k
  = ok (.done sums) := by
  unfold symm_optimized.symm_loop0_loop1.body
  have hkm' : ¬ k < m := hkm
  rw [if_neg hkm']

/-- Optimized Left c-update j-loop body terminates immediately when `j ≥ n`. -/
theorem left_c_update_jloop_body_terminal
  (n : Std.Usize) (alpha beta : Std.I32) (sums : alloc.vec.Vec Std.I32)
  (c_row_start : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (hjn : ¬ j.val < n.val) :
  symm_optimized.symm_loop0_loop2.body n alpha beta sums c_row_start c j
  = ok (.done c) := by
  unfold symm_optimized.symm_loop0_loop2.body
  have hjn' : ¬ j < n := hjn
  rw [if_neg hjn']

/-- Detailed body extraction for the original Left inner k-loop. When body
    returns `cont (sum1, k1)`, exposes all 8 intermediate computations and
    `sum1 = sum + a[i*a_dim+k] * b[k*n+j]`. -/
theorem original_left_kbody_cont_form
  (m n : Std.Usize) (a b : Slice Std.I32) (a_dim : Std.Usize)
  (i j : Std.Usize) (sum : Std.I32) (k : Std.Usize)
  (sum1 : Std.I32) (k1 : Std.Usize)
  (hbody : symm_original.symm_loop0_loop0_loop0.body m n a b a_dim i j sum k
            = ok (.cont (sum1, k1))) :
  ∃ (i1 i2 : Std.Usize) (a_value : Std.I32) (i4 i5 : Std.Usize) (b_value : Std.I32)
    (prod : Std.I32),
    k.val < m.val ∧
    i * a_dim = ok i1 ∧
    i1 + k = ok i2 ∧
    Slice.index_usize a i2 = ok a_value ∧
    k * n = ok i4 ∧
    i4 + j = ok i5 ∧
    Slice.index_usize b i5 = ok b_value ∧
    a_value * b_value = ok prod ∧
    sum + prod = ok sum1 ∧
    k1.val = k.val + 1 := by
  unfold symm_original.symm_loop0_loop0_loop0.body at hbody
  by_cases hkm : k.val < m.val
  · rw [if_pos (show k < m from hkm)] at hbody
    -- 9 binds: i1, i2, i3 (a_value), i4, i5, i6 (b_value), i7 (prod), sum1, k1
    obtain ⟨i1, hi1_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨i2, hi2_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨a_value, ha_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨i4, hi4_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨i5, hi5_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨b_value, hb_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨prod, hprod_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨sum1', hsum1_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨k1', hk1_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    have hinj : (ControlFlow.cont (sum1', k1') : ControlFlow _ _)
                = ControlFlow.cont (sum1, k1) := ok.inj hbody
    injection hinj with hpair
    have hpair_split := Prod.mk.inj hpair
    have hsum1_eq2 : sum1' = sum1 := hpair_split.1
    have hk1_eq2 : k1' = k1 := hpair_split.2
    -- Derive k1.val = k.val + 1
    have hk1_val : k1.val = k.val + 1 := by
      have hequiv := Std.UScalar.add_equiv k (1#usize : Std.Usize)
      rw [hk1_eq] at hequiv
      have h1 : (1#usize : Std.Usize).val = 1 := by rfl
      rw [← hk1_eq2]
      omega
    refine ⟨i1, i2, a_value, i4, i5, b_value, prod,
            hkm, hi1_eq, hi2_eq, ha_eq, hi4_eq, hi5_eq, hb_eq, hprod_eq, ?_, hk1_val⟩
    rw [← hsum1_eq2]; exact hsum1_eq
  · have hkm' : ¬ k < m := hkm
    rw [if_neg hkm'] at hbody
    have hinj := ok.inj hbody
    cases hinj

/-- Original Left inner k-loop terminal: when k ≥ m, returns ok sum. -/
theorem original_left_kloop_terminal
  (m n : Std.Usize) (a b : Slice Std.I32) (a_dim : Std.Usize)
  (i j : Std.Usize) (sum : Std.I32) (k : Std.Usize)
  (hkm : ¬ k.val < m.val) :
  symm_original.symm_loop0_loop0_loop0 m n a b a_dim i j sum k = ok sum := by
  have hkm' : ¬ k < m := hkm
  unfold symm_original.symm_loop0_loop0_loop0
  rw [loop_unfold]
  simp only []
  unfold symm_original.symm_loop0_loop0_loop0.body
  rw [if_neg hkm']

/-- Original Left inner k-loop one-step: when k < m, the loop decomposes into
    a body step + the rest. -/
theorem original_left_kloop_one_step
  (m n : Std.Usize) (a b : Slice Std.I32) (a_dim : Std.Usize)
  (i j : Std.Usize) (sum : Std.I32) (k : Std.Usize) (res : Std.I32)
  (hkm : k.val < m.val)
  (hres : symm_original.symm_loop0_loop0_loop0 m n a b a_dim i j sum k = ok res) :
  ∃ (sum1 : Std.I32) (k1 : Std.Usize),
    symm_original.symm_loop0_loop0_loop0.body m n a b a_dim i j sum k
      = ok (.cont (sum1, k1)) ∧
    k1.val = k.val + 1 ∧
    symm_original.symm_loop0_loop0_loop0 m n a b a_dim i j sum1 k1 = ok res := by
  unfold symm_original.symm_loop0_loop0_loop0 at hres
  rw [loop_unfold] at hres
  simp only [] at hres
  cases hbody : symm_original.symm_loop0_loop0_loop0.body m n a b a_dim i j sum k with
  | ok cf =>
    rw [hbody] at hres
    cases cf with
    | cont state =>
      obtain ⟨sum1, k1⟩ := state
      simp only at hres
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk1_val⟩ :=
        original_left_kbody_cont_form m n a b a_dim i j sum k sum1 k1 hbody
      exact ⟨sum1, k1, rfl, hk1_val, hres⟩
    | done v =>
      simp only at hres
      unfold symm_original.symm_loop0_loop0_loop0.body at hbody
      rw [if_pos (show k < m from hkm)] at hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      cases ok.inj hbody
  | fail e => rw [hbody] at hres; simp at hres
  | div => rw [hbody] at hres; simp at hres

/-- Original Left j-loop body content. When the body (Left branch) returns
    `cont (.Left, c1, j1)`, exposes the inner k-loop result `sum` and the c-update. -/
theorem original_left_jbody_cont_form
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (a_dim : Std.Usize) (i : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (c1 : Slice Std.I32) (j1 : Std.Usize)
  (hbody : symm_original.symm_loop0_loop0.body m n alpha a b beta a_dim i .Left c j
            = ok (.cont (.Left, c1, j1))) :
  ∃ (sum : Std.I32) (i1 : Std.Usize) (index : Std.Usize) (i2 : Std.I32)
    (c_old : Std.I32) (i4 : Std.I32) (i5 : Std.I32),
    j.val < n.val ∧
    symm_original.symm_loop0_loop0_loop0 m n a b a_dim i j 0#i32 0#usize = ok sum ∧
    i * n = ok i1 ∧
    i1 + j = ok index ∧
    alpha * sum = ok i2 ∧
    Slice.index_usize c index = ok c_old ∧
    beta * c_old = ok i4 ∧
    i2 + i4 = ok i5 ∧
    c1.val = c.val.set index.val i5 ∧
    j1.val = j.val + 1 := by
  unfold symm_original.symm_loop0_loop0.body at hbody
  by_cases hjn : j.val < n.val
  · rw [if_pos (show j < n from hjn)] at hbody
    simp only at hbody
    -- 9 binds: sum, i1, index, i2, c_old (i3), i4, i5, s, j1
    obtain ⟨sum, hsum_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨i1, hi1_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨index, hidx_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨i2, hi2_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨c_old, hc_old_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨i4, hi4_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨i5, hi5_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨s, hupd_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨j1', hj1_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    have hinj : (ControlFlow.cont (symm_original.OriginalSide.Left, s, j1') :
                  ControlFlow _ _)
                = ControlFlow.cont (.Left, c1, j1) := ok.inj hbody
    injection hinj with hpair
    have hsplit1 := Prod.mk.inj hpair
    -- hsplit1.1 : .Left = .Left, hsplit1.2 : (s, j1') = (c1, j1)
    have hsplit2 := Prod.mk.inj hsplit1.2
    have hs_c1 : s = c1 := hsplit2.1
    have hj1_eq2 : j1' = j1 := hsplit2.2
    have hj1_val : j1.val = j.val + 1 := by
      have hequiv := Std.UScalar.add_equiv j (1#usize : Std.Usize)
      rw [hj1_eq] at hequiv
      have h1 : (1#usize : Std.Usize).val = 1 := by rfl
      rw [← hj1_eq2]; omega
    -- c1.val = c.val.set index.val i5
    unfold Slice.update at hupd_eq
    cases hidx_check : (c.val[index.val]? : Option Std.I32) with
    | none => rw [hidx_check] at hupd_eq; simp at hupd_eq
    | some _ =>
      rw [hidx_check] at hupd_eq
      simp only at hupd_eq
      have hs_def : (⟨c.val.set index.val i5,
                      by have := c.property; simp [*]⟩ : Slice Std.I32) = s :=
        ok.inj hupd_eq
      have hc1_val : c1.val = c.val.set index.val i5 := by
        rw [← hs_c1, ← hs_def]
      exact ⟨sum, i1, index, i2, c_old, i4, i5,
              hjn, hsum_eq, hi1_eq, hidx_eq, hi2_eq, hc_old_eq, hi4_eq, hi5_eq,
              hc1_val, hj1_val⟩
  · have hjn' : ¬ j < n := hjn
    rw [if_neg hjn'] at hbody
    have hinj := ok.inj hbody
    cases hinj

/-- Original Left j-loop terminates immediately when j ≥ n. -/
theorem original_left_jloop_terminal
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (a_dim : Std.Usize) (i : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (hjn : ¬ j.val < n.val) :
  symm_original.symm_loop0_loop0 .Left m n alpha a b beta c a_dim i j
    = ok (.Left, c) := by
  have hjn' : ¬ j < n := hjn
  unfold symm_original.symm_loop0_loop0
  rw [loop_unfold]
  simp only []
  unfold symm_original.symm_loop0_loop0.body
  rw [if_neg hjn']

/-- Original Left j-loop one-step decomposition: when j < n and loop succeeds,
    there is a body step + the rest. The body's side tag stays as `.Left`. -/
theorem original_left_jloop_one_step
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (a_dim : Std.Usize) (i : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (res : symm_original.OriginalSide × Slice Std.I32)
  (hjn : j.val < n.val)
  (hres : symm_original.symm_loop0_loop0 .Left m n alpha a b beta c a_dim i j
            = ok res) :
  ∃ (c1 : Slice Std.I32) (j1 : Std.Usize),
    symm_original.symm_loop0_loop0.body m n alpha a b beta a_dim i .Left c j
      = ok (.cont (.Left, c1, j1)) ∧
    j1.val = j.val + 1 ∧
    symm_original.symm_loop0_loop0 .Left m n alpha a b beta c1 a_dim i j1 = ok res := by
  unfold symm_original.symm_loop0_loop0 at hres
  rw [loop_unfold] at hres
  simp only [] at hres
  cases hbody : symm_original.symm_loop0_loop0.body m n alpha a b beta a_dim i
                  .Left c j with
  | ok cf =>
    rw [hbody] at hres
    cases cf with
    | cont state =>
      obtain ⟨side1, c1, j1⟩ := state
      simp only at hres
      -- side1 should be .Left since the body preserves the side tag
      -- Show by inspecting body
      have hside_left : side1 = .Left := by
        unfold symm_original.symm_loop0_loop0.body at hbody
        by_cases hjn_alt : j.val < n.val
        · rw [if_pos (show j < n from hjn_alt)] at hbody
          simp only at hbody
          -- Body's Left branch produces (.Left, ...)
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          have hinj : (ControlFlow.cont (symm_original.OriginalSide.Left, _, _) :
                        ControlFlow _ _)
                      = ControlFlow.cont (side1, c1, j1) := ok.inj hbody
          injection hinj with hpair
          have hsplit := Prod.mk.inj hpair
          exact hsplit.1.symm
        · -- ¬ j < n: body returns done, not cont. Contradiction with cases.
          rw [if_neg (show ¬ j < n from hjn_alt)] at hbody
          have := ok.inj hbody
          cases this
      subst hside_left
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hj1_val⟩ :=
        original_left_jbody_cont_form m n alpha beta a b a_dim i c j c1 j1 hbody
      exact ⟨c1, j1, rfl, hj1_val, hres⟩
    | done dpair =>
      -- done with j < n: contradiction
      simp only at hres
      unfold symm_original.symm_loop0_loop0.body at hbody
      rw [if_pos (show j < n from hjn)] at hbody
      simp only at hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      cases ok.inj hbody
  | fail e => rw [hbody] at hres; simp at hres
  | div => rw [hbody] at hres; simp at hres

/-- Original Left j-loop body preserves cells of c at indices below `i*n + j`
    (since body modifies only index = i*n + j). -/
theorem original_left_jbody_preserves_below
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (a_dim : Std.Usize) (i : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (c1 : Slice Std.I32) (j1 : Std.Usize)
  (hbody : symm_original.symm_loop0_loop0.body m n alpha a b beta a_dim i .Left c j
            = ok (.cont (.Left, c1, j1)))
  (idx : Nat) (hidx : idx < i.val * n.val + j.val) :
  c1.val[idx]? = c.val[idx]? := by
  obtain ⟨_, i1, index, _, _, _, _, _, _, hi1_eq, hidx_eq, _, _, _, _, hc1_set, _⟩ :=
    original_left_jbody_cont_form m n alpha beta a b a_dim i c j c1 j1 hbody
  -- Note: positions verified — hi1_eq : i*n = ok i1, hidx_eq : i1+j = ok index
  -- i1.val = i.val * n.val
  have hi1_val : i1.val = i.val * n.val := by
    have hequiv := Std.UScalar.mul_equiv i n
    rw [show Std.UScalar.mul i n = i * n from rfl, hi1_eq] at hequiv
    omega
  have hindex_val : index.val = i1.val + j.val := by
    have hequiv := Std.UScalar.add_equiv i1 j
    rw [hidx_eq] at hequiv
    omega
  have hindex_ne_idx : Nat.not_eq index.val idx := by unfold Nat.not_eq; omega
  rw [hc1_set]
  rw [List.getElem?_set_neq]
  exact hindex_ne_idx

/-- Original Left j-loop body preserves cells outside the row `[i*n, i*n + n)`. -/
theorem original_left_jbody_preserves_outside_row
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (a_dim : Std.Usize) (i : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (c1 : Slice Std.I32) (j1 : Std.Usize)
  (hbody : symm_original.symm_loop0_loop0.body m n alpha a b beta a_dim i .Left c j
            = ok (.cont (.Left, c1, j1)))
  (idx : Nat)
  (hidx_out : idx < i.val * n.val ∨ i.val * n.val + n.val ≤ idx) :
  c1.val[idx]? = c.val[idx]? := by
  obtain ⟨_, i1, index, _, _, _, _, hjn, _, hi1_eq, hidx_eq, _, _, _, _, hc1_set, _⟩ :=
    original_left_jbody_cont_form m n alpha beta a b a_dim i c j c1 j1 hbody
  have hi1_val : i1.val = i.val * n.val := by
    have hequiv := Std.UScalar.mul_equiv i n
    rw [show Std.UScalar.mul i n = i * n from rfl, hi1_eq] at hequiv
    omega
  have hindex_val : index.val = i1.val + j.val := by
    have hequiv := Std.UScalar.add_equiv i1 j
    rw [hidx_eq] at hequiv
    omega
  have hindex_ne_idx : Nat.not_eq index.val idx := by
    unfold Nat.not_eq
    rcases hidx_out with h | h
    · omega
    · omega
  rw [hc1_set]
  rw [List.getElem?_set_neq]
  exact hindex_ne_idx

/-- Auxiliary: original Left j-loop preserves cells below `i*n + j_start`. -/
theorem original_left_jloop_preserves_below_aux
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (a_dim : Std.Usize) (i j_start : Std.Usize) :
  ∀ (d : Nat) (c : Slice Std.I32) (j : Std.Usize)
    (res : symm_original.OriginalSide × Slice Std.I32) (idx : Nat),
    j_start.val ≤ j.val →
    idx < i.val * n.val + j_start.val →
    n.val - j.val ≤ d →
    symm_original.symm_loop0_loop0 .Left m n alpha a b beta c a_dim i j = ok res →
    res.2.val[idx]? = c.val[idx]? := by
  intro d
  induction d with
  | zero =>
    intro c j res idx hj_start hidx hd hres
    have hjn : ¬ j.val < n.val := by omega
    have hterm := original_left_jloop_terminal m n alpha beta a b a_dim i c j hjn
    rw [hterm] at hres
    have : (.Left, c) = res := ok.inj hres
    rw [← this]
  | succ d' ih =>
    intro c j res idx hj_start hidx hd hres
    by_cases hjn : j.val < n.val
    · obtain ⟨c1, j1, hbody, hj1, hrec⟩ :=
        original_left_jloop_one_step m n alpha beta a b a_dim i c j res hjn hres
      have hj1_ge : j_start.val ≤ j1.val := by omega
      have hd' : n.val - j1.val ≤ d' := by omega
      have hrec_res := ih c1 j1 res idx hj1_ge hidx hd' hrec
      have hbody_pres := original_left_jbody_preserves_below m n alpha beta a b a_dim i
                          c j c1 j1 hbody idx (by omega)
      rw [hrec_res, hbody_pres]
    · have hterm := original_left_jloop_terminal m n alpha beta a b a_dim i c j
                      (by omega)
      rw [hterm] at hres
      have : (.Left, c) = res := ok.inj hres
      rw [← this]

theorem original_left_jloop_preserves_below
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (a_dim : Std.Usize) (i : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (res : symm_original.OriginalSide × Slice Std.I32)
  (hres : symm_original.symm_loop0_loop0 .Left m n alpha a b beta c a_dim i j = ok res)
  (idx : Nat) (hidx : idx < i.val * n.val + j.val) :
  res.2.val[idx]? = c.val[idx]? :=
  original_left_jloop_preserves_below_aux m n alpha beta a b a_dim i j
    (n.val - j.val) c j res idx (le_refl _) hidx (le_refl _) hres

/-- Original Left j-loop preserves cells outside the i-th row `[i*n, i*n+n)`. -/
theorem original_left_jloop_preserves_outside_row_aux
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (a_dim : Std.Usize) (i : Std.Usize) :
  ∀ (d : Nat) (c : Slice Std.I32) (j : Std.Usize)
    (res : symm_original.OriginalSide × Slice Std.I32) (idx : Nat),
    (idx < i.val * n.val ∨ i.val * n.val + n.val ≤ idx) →
    n.val - j.val ≤ d →
    symm_original.symm_loop0_loop0 .Left m n alpha a b beta c a_dim i j = ok res →
    res.2.val[idx]? = c.val[idx]? := by
  intro d
  induction d with
  | zero =>
    intro c j res idx hidx hd hres
    have hjn : ¬ j.val < n.val := by omega
    have hterm := original_left_jloop_terminal m n alpha beta a b a_dim i c j hjn
    rw [hterm] at hres
    have : (.Left, c) = res := ok.inj hres
    rw [← this]
  | succ d' ih =>
    intro c j res idx hidx hd hres
    by_cases hjn : j.val < n.val
    · obtain ⟨c1, j1, hbody, hj1, hrec⟩ :=
        original_left_jloop_one_step m n alpha beta a b a_dim i c j res hjn hres
      have hd' : n.val - j1.val ≤ d' := by omega
      have hrec_res := ih c1 j1 res idx hidx hd' hrec
      have hbody_pres := original_left_jbody_preserves_outside_row m n alpha beta a b
                          a_dim i c j c1 j1 hbody idx hidx
      rw [hrec_res, hbody_pres]
    · have hterm := original_left_jloop_terminal m n alpha beta a b a_dim i c j
                      (by omega)
      rw [hterm] at hres
      have : (.Left, c) = res := ok.inj hres
      rw [← this]

theorem original_left_jloop_preserves_outside_row
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (a_dim : Std.Usize) (i : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (res : symm_original.OriginalSide × Slice Std.I32)
  (hres : symm_original.symm_loop0_loop0 .Left m n alpha a b beta c a_dim i j = ok res)
  (idx : Nat) (hidx : idx < i.val * n.val ∨ i.val * n.val + n.val ≤ idx) :
  res.2.val[idx]? = c.val[idx]? :=
  original_left_jloop_preserves_outside_row_aux m n alpha beta a b a_dim i
    (n.val - j.val) c j res idx hidx (le_refl _) hres

/-- First-iteration cell content for original Left j-loop. -/
theorem original_left_jloop_first_cell
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (a_dim : Std.Usize) (i : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (res : symm_original.OriginalSide × Slice Std.I32)
  (hjn : j.val < n.val)
  (hres : symm_original.symm_loop0_loop0 .Left m n alpha a b beta c a_dim i j = ok res) :
  ∃ (sum : Std.I32) (i1 index : Std.Usize) (i2 c_old i4 i5 : Std.I32),
    symm_original.symm_loop0_loop0_loop0 m n a b a_dim i j 0#i32 0#usize = ok sum ∧
    i * n = ok i1 ∧
    i1 + j = ok index ∧
    alpha * sum = ok i2 ∧
    Slice.index_usize c index = ok c_old ∧
    beta * c_old = ok i4 ∧
    i2 + i4 = ok i5 ∧
    res.2.val[index.val]? = some i5 := by
  obtain ⟨c1, j1, hbody, hj1, hrec⟩ :=
    original_left_jloop_one_step m n alpha beta a b a_dim i c j res hjn hres
  obtain ⟨sum, i1, index, i2, c_old, i4, i5,
          _, hsum_eq, hi1_eq, hidx_eq, hi2_eq, hc_old_eq, hi4_eq, hi5_eq,
          hc1_set, _⟩ :=
    original_left_jbody_cont_form m n alpha beta a b a_dim i c j c1 j1 hbody
  -- The rest of the loop preserves cell at index (since index = i*n + j < i*n + j+1 = i*n + j1)
  have hi1_val : i1.val = i.val * n.val := by
    have hequiv := Std.UScalar.mul_equiv i n
    rw [show Std.UScalar.mul i n = i * n from rfl, hi1_eq] at hequiv
    omega
  have hindex_val : index.val = i.val * n.val + j.val := by
    have hequiv := Std.UScalar.add_equiv i1 j
    rw [hidx_eq] at hequiv
    omega
  have hidx_below : index.val < i.val * n.val + j1.val := by omega
  have hres_pres := original_left_jloop_preserves_below m n alpha beta a b a_dim i c1
                      j1 res hrec index.val hidx_below
  refine ⟨sum, i1, index, i2, c_old, i4, i5,
          hsum_eq, hi1_eq, hidx_eq, hi2_eq, hc_old_eq, hi4_eq, hi5_eq, ?_⟩
  rw [hres_pres]
  rw [hc1_set]
  rw [List.getElem?_set_self]
  have hbound : index.val < c.val.length := by
    have hsj_some : (↑c : List Std.I32)[index.val]? = some c_old :=
      index_usize_eq_some _ _ _ hc_old_eq
    exact (List.getElem?_eq_some_iff.mp hsj_some).1
  exact hbound

/-- Strong each-cell content for original Left j-loop. For each j' in [j_start, n),
    the result's cell at i*n + j' equals (alpha * inner_kloop_result + beta * c[i*n+j'])
    using ORIGINAL c. -/
theorem original_left_jloop_each_cell_strong_aux
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (a_dim : Std.Usize) (i : Std.Usize) :
  ∀ (d : Nat) (c : Slice Std.I32) (j : Std.Usize)
    (res : symm_original.OriginalSide × Slice Std.I32) (j' : Std.Usize),
    j.val ≤ j'.val →
    j'.val < n.val →
    n.val - j.val ≤ d →
    symm_original.symm_loop0_loop0 .Left m n alpha a b beta c a_dim i j = ok res →
    ∃ (sum : Std.I32) (i1 index : Std.Usize) (i2 c_old i4 i5 : Std.I32),
      symm_original.symm_loop0_loop0_loop0 m n a b a_dim i j' 0#i32 0#usize = ok sum ∧
      i * n = ok i1 ∧
      i1 + j' = ok index ∧
      alpha * sum = ok i2 ∧
      Slice.index_usize c index = ok c_old ∧
      beta * c_old = ok i4 ∧
      i2 + i4 = ok i5 ∧
      res.2.val[index.val]? = some i5 := by
  intro d
  induction d with
  | zero =>
    intro c j res j' hj_j' hj'_n hd hres
    exfalso; omega
  | succ d' ih =>
    intro c j res j' hj_j' hj'_n hd hres
    by_cases heq : j.val = j'.val
    · have hjn : j.val < n.val := by omega
      obtain ⟨sum, i1, index, i2, c_old, i4, i5,
              hsum_eq, hi1_eq, hidx_eq, hi2_eq, hc_old_eq, hi4_eq, hi5_eq, hres_at⟩ :=
        original_left_jloop_first_cell m n alpha beta a b a_dim i c j res hjn hres
      have hjj' : j = j' := usize_val_inj j j' heq
      refine ⟨sum, i1, index, i2, c_old, i4, i5, ?_, hi1_eq, ?_, hi2_eq,
              hc_old_eq, hi4_eq, hi5_eq, hres_at⟩
      · rw [← hjj']; exact hsum_eq
      · rw [← hjj']; exact hidx_eq
    · have hj_lt_j' : j.val < j'.val := by omega
      have hjn : j.val < n.val := by omega
      obtain ⟨c1, j1, hbody, hj1, hrec⟩ :=
        original_left_jloop_one_step m n alpha beta a b a_dim i c j res hjn hres
      have hj1_j' : j1.val ≤ j'.val := by omega
      have hd' : n.val - j1.val ≤ d' := by omega
      obtain ⟨sum, i1, index, i2, c1_old, i4, i5,
              hsum_eq, hi1_eq, hidx_eq, hi2_eq, hc1_old_eq, hi4_eq, hi5_eq, hres_at⟩ :=
        ih c1 j1 res j' hj1_j' hj'_n hd' hrec
      -- Bridge c1's value at index back to c via body's c1 = c.set body_idx _
      obtain ⟨_, body_i1, body_idx, _, _, _, _, _, _, hbody_i1_eq, hbody_idx_eq,
              _, _, _, _, hc1_set, _⟩ :=
        original_left_jbody_cont_form m n alpha beta a b a_dim i c j c1 j1 hbody
      have hbody_i1_val : body_i1.val = i.val * n.val := by
        have hequiv := Std.UScalar.mul_equiv i n
        rw [show Std.UScalar.mul i n = i * n from rfl, hbody_i1_eq] at hequiv
        omega
      have hbody_idx_val : body_idx.val = i.val * n.val + j.val := by
        have hequiv := Std.UScalar.add_equiv body_i1 j
        rw [hbody_idx_eq] at hequiv
        omega
      have hi1_val : i1.val = i.val * n.val := by
        have hequiv := Std.UScalar.mul_equiv i n
        rw [show Std.UScalar.mul i n = i * n from rfl, hi1_eq] at hequiv
        omega
      have hindex_val : index.val = i.val * n.val + j'.val := by
        have hequiv := Std.UScalar.add_equiv i1 j'
        rw [hidx_eq] at hequiv
        omega
      have hindex_ne_body_idx : body_idx.val ≠ index.val := by omega
      have hpres_cell : c1.val[index.val]? = c.val[index.val]? := by
        rw [hc1_set]
        rw [List.getElem?_set_neq]
        unfold Nat.not_eq; omega
      have hidx_eq_slice : Slice.index_usize c index = Slice.index_usize c1 index := by
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hpres_cell]
      have hc_old_eq : Slice.index_usize c index = ok c1_old := by
        rw [hidx_eq_slice]; exact hc1_old_eq
      refine ⟨sum, i1, index, i2, c1_old, i4, i5, hsum_eq, hi1_eq, hidx_eq, hi2_eq,
              hc_old_eq, hi4_eq, hi5_eq, hres_at⟩

theorem original_left_jloop_each_cell_strong
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (a_dim : Std.Usize) (i : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (res : symm_original.OriginalSide × Slice Std.I32) (j' : Std.Usize)
  (hj_j' : j.val ≤ j'.val) (hj'_n : j'.val < n.val)
  (hres : symm_original.symm_loop0_loop0 .Left m n alpha a b beta c a_dim i j = ok res) :
  ∃ (sum : Std.I32) (i1 index : Std.Usize) (i2 c_old i4 i5 : Std.I32),
    symm_original.symm_loop0_loop0_loop0 m n a b a_dim i j' 0#i32 0#usize = ok sum ∧
    i * n = ok i1 ∧
    i1 + j' = ok index ∧
    alpha * sum = ok i2 ∧
    Slice.index_usize c index = ok c_old ∧
    beta * c_old = ok i4 ∧
    i2 + i4 = ok i5 ∧
    res.2.val[index.val]? = some i5 :=
  original_left_jloop_each_cell_strong_aux m n alpha beta a b a_dim i
    (n.val - j.val) c j res j' hj_j' hj'_n (le_refl _) hres

/-- Original outer-i body (for Left) preserves cells outside the i-th row.
    The body calls the j-loop which preserves cells outside [i*n, i*n + n). -/
theorem original_left_outer_ibody_preserves_outside_irow
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (a_dim : Std.Usize) (c : Slice Std.I32) (i : Std.Usize)
  (c1 : Slice Std.I32) (i1 : Std.Usize)
  (hbody : symm_original.symm_loop0.body m n alpha a b beta a_dim .Left c i
            = ok (.cont (.Left, c1, i1)))
  (idx : Nat)
  (hidx_out : idx < i.val * n.val ∨ i.val * n.val + n.val ≤ idx) :
  c1.val[idx]? = c.val[idx]? := by
  unfold symm_original.symm_loop0.body at hbody
  by_cases him : i.val < m.val
  · rw [if_pos (show i < m from him)] at hbody
    simp only at hbody
    obtain ⟨pair, hjloop_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨side1, c1_j⟩ := pair
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    have hinj : (ControlFlow.cont (side1, c1_j, _) : ControlFlow _ _)
                = ControlFlow.cont (.Left, c1, i1) := ok.inj hbody
    injection hinj with hpair
    have hsplit1 := Prod.mk.inj hpair
    have hsplit2 := Prod.mk.inj hsplit1.2
    have hside_left : side1 = .Left := hsplit1.1
    have hc1_eq : c1_j = c1 := hsplit2.1
    -- Now hjloop_eq has (side1, c1_j) which equals (.Left, c1). Apply j-loop preserves_outside_row.
    have hjloop_eq' : symm_original.symm_loop0_loop0 .Left m n alpha a b beta c a_dim i
                       0#usize = ok (side1, c1_j) := hjloop_eq
    have := original_left_jloop_preserves_outside_row m n alpha beta a b a_dim i c
              0#usize (side1, c1_j) hjloop_eq' idx hidx_out
    -- this : (side1, c1_j).2.val[idx]? = c.val[idx]?, i.e., c1_j.val[idx]? = c.val[idx]?
    rw [← hc1_eq]
    exact this
  · have him' : ¬ i < m := him
    rw [if_neg him'] at hbody
    have hinj := ok.inj hbody
    cases hinj

/-- The j-loop on `.Left` returns a result with side = `.Left`. -/
theorem original_left_jloop_returns_left_aux
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (a_dim : Std.Usize) (i : Std.Usize) :
  ∀ (d : Nat) (c : Slice Std.I32) (j : Std.Usize)
    (res : symm_original.OriginalSide × Slice Std.I32),
    n.val - j.val ≤ d →
    symm_original.symm_loop0_loop0 .Left m n alpha a b beta c a_dim i j = ok res →
    res.1 = .Left := by
  intro d
  induction d with
  | zero =>
    intro c j res hd hres
    have hjn : ¬ j.val < n.val := by omega
    have hterm := original_left_jloop_terminal m n alpha beta a b a_dim i c j hjn
    rw [hterm] at hres
    have : (symm_original.OriginalSide.Left, c) = res := ok.inj hres
    rw [← this]
  | succ d' ih =>
    intro c j res hd hres
    by_cases hjn : j.val < n.val
    · obtain ⟨c1, j1, _, hj1, hrec⟩ :=
        original_left_jloop_one_step m n alpha beta a b a_dim i c j res hjn hres
      have hd' : n.val - j1.val ≤ d' := by omega
      exact ih c1 j1 res hd' hrec
    · have hterm := original_left_jloop_terminal m n alpha beta a b a_dim i c j
                      (by omega)
      rw [hterm] at hres
      have : (symm_original.OriginalSide.Left, c) = res := ok.inj hres
      rw [← this]

theorem original_left_jloop_returns_left
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (a_dim : Std.Usize) (i : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (res : symm_original.OriginalSide × Slice Std.I32)
  (hres : symm_original.symm_loop0_loop0 .Left m n alpha a b beta c a_dim i j = ok res) :
  res.1 = .Left :=
  original_left_jloop_returns_left_aux m n alpha beta a b a_dim i
    (n.val - j.val) c j res (le_refl _) hres

/-- Original outer-i loop (for Left) terminates when i ≥ m. -/
theorem original_left_outer_iloop_terminal
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (a_dim : Std.Usize) (c : Slice Std.I32) (i : Std.Usize)
  (him : ¬ i.val < m.val) :
  symm_original.symm_loop0 .Left m n alpha a b beta c a_dim i = ok c := by
  have him' : ¬ i < m := him
  unfold symm_original.symm_loop0
  rw [loop_unfold]
  simp only []
  unfold symm_original.symm_loop0.body
  rw [if_neg him']

/-- Original outer-i loop (for Left) one-step decomposition. -/
theorem original_left_outer_iloop_one_step
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (a_dim : Std.Usize) (c : Slice Std.I32) (i : Std.Usize) (res : Slice Std.I32)
  (him : i.val < m.val)
  (hres : symm_original.symm_loop0 .Left m n alpha a b beta c a_dim i = ok res) :
  ∃ (c1 : Slice Std.I32) (i1 : Std.Usize),
    symm_original.symm_loop0.body m n alpha a b beta a_dim .Left c i
      = ok (.cont (.Left, c1, i1)) ∧
    i1.val = i.val + 1 ∧
    symm_original.symm_loop0 .Left m n alpha a b beta c1 a_dim i1 = ok res := by
  unfold symm_original.symm_loop0 at hres
  rw [loop_unfold] at hres
  simp only [] at hres
  cases hbody : symm_original.symm_loop0.body m n alpha a b beta a_dim .Left c i with
  | ok cf =>
    rw [hbody] at hres
    cases cf with
    | cont state =>
      obtain ⟨side1, c1, i1⟩ := state
      simp only at hres
      -- Use returns_left to show side1 = .Left
      have hside_left : side1 = .Left := by
        unfold symm_original.symm_loop0.body at hbody
        rw [if_pos (show i < m from him)] at hbody
        simp only at hbody
        obtain ⟨pair, hjloop_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨side2, c2⟩ := pair
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        have hinj : (ControlFlow.cont (side2, c2, _) : ControlFlow _ _)
                    = ControlFlow.cont (side1, c1, i1) := ok.inj hbody
        injection hinj with hpair
        have hsplit := Prod.mk.inj hpair
        have hside2_left : side2 = .Left :=
          original_left_jloop_returns_left m n alpha beta a b a_dim i c 0#usize
            (side2, c2) hjloop_eq
        rw [← hsplit.1]
        exact hside2_left
      subst hside_left
      -- Now extract i1.val = i.val + 1 from body
      have hi1_val : i1.val = i.val + 1 := by
        unfold symm_original.symm_loop0.body at hbody
        rw [if_pos (show i < m from him)] at hbody
        simp only at hbody
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨i1', hi1_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        have hinj : (ControlFlow.cont (_, _, i1') : ControlFlow _ _)
                    = ControlFlow.cont (symm_original.OriginalSide.Left, c1, i1) := ok.inj hbody
        injection hinj with hpair
        have hsplit1 := Prod.mk.inj hpair
        have hsplit2 := Prod.mk.inj hsplit1.2
        have hi1_eq2 : i1' = i1 := hsplit2.2
        have hequiv := Std.UScalar.add_equiv i (1#usize : Std.Usize)
        rw [hi1_eq] at hequiv
        have h1 : (1#usize : Std.Usize).val = 1 := by rfl
        rw [← hi1_eq2]
        omega
      exact ⟨c1, i1, rfl, hi1_val, hres⟩
    | done v =>
      simp only at hres
      unfold symm_original.symm_loop0.body at hbody
      rw [if_pos (show i < m from him)] at hbody
      simp only at hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      cases ok.inj hbody
  | fail e => rw [hbody] at hres; simp at hres
  | div => rw [hbody] at hres; simp at hres

/-- Original Left inner k-loop body terminates immediately when `k ≥ m`. -/
theorem original_left_kloop_body_terminal
  (m n : Std.Usize) (a b : Slice Std.I32) (a_dim i j : Std.Usize)
  (sum : Std.I32) (k : Std.Usize)
  (hkm : ¬ k.val < m.val) :
  symm_original.symm_loop0_loop0_loop0.body m n a b a_dim i j sum k
  = ok (.done sum) := by
  unfold symm_original.symm_loop0_loop0_loop0.body
  have hkm' : ¬ k < m := hkm
  rw [if_neg hkm']

/-- Optimized Left outer-i body terminates when `i ≥ m`. -/
theorem left_outer_ibody_terminal
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i : Std.Usize)
  (him : ¬ i.val < m.val) :
  symm_optimized.symm_loop0.body m n alpha a b beta c sums i = ok (.done c) := by
  unfold symm_optimized.symm_loop0.body
  have him' : ¬ i < m := him
  rw [if_neg him']

/-- Original outer-i body (for any side) terminates when `i ≥ m`. -/
theorem original_outer_ibody_terminal
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (a_dim : Std.Usize) (side : symm_original.OriginalSide)
  (c : Slice Std.I32) (i : Std.Usize)
  (him : ¬ i.val < m.val) :
  symm_original.symm_loop0.body m n alpha a b beta a_dim side c i = ok (.done c) := by
  unfold symm_original.symm_loop0.body
  have him' : ¬ i < m := him
  rw [if_neg him']

/-- Helper: if the optimized Left inner j-loop body returns `cont (sums1, j1)`
    (active branch), then sums1.length = sums.length and j1.val = j.val + 1. -/
theorem left_inner_jbody_cont_props
  (n : Std.Usize) (b : Slice Std.I32) (a_value : Std.I32)
  (b_row_start : Std.Usize) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
  (sums1 : alloc.vec.Vec Std.I32) (j1 : Std.Usize)
  (hbody : symm_optimized.symm_loop0_loop1_loop0.body n b a_value b_row_start sums j
            = ok (.cont (sums1, j1))) :
  sums1.length = sums.length ∧ ∃ (hjn : j.val < n.val), j1.val = j.val + 1 := by
  unfold symm_optimized.symm_loop0_loop1_loop0.body at hbody
  by_cases hjn : j.val < n.val
  · rw [if_pos (show j < n from hjn)] at hbody
    -- Walk through the 7-step bind chain
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    -- Next is the let binding for index_mut: `let (i3, index_mut_back) ← index_mut ...`
    -- Treat this as a do-bind extracting a pair
    obtain ⟨pair, hpair_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨i3, index_mut_back⟩ := pair
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨j1', hj1_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    -- Now hbody : ok (cont (index_mut_back i4, j1')) = ok (cont (sums1, j1))
    simp only at hbody
    have hinj : (ControlFlow.cont (index_mut_back ‹Std.I32›, j1') : ControlFlow _ _)
                = ControlFlow.cont (sums1, j1) := ok.inj hbody
    injection hinj with hpair_eq2
    have hpair_split := Prod.mk.inj hpair_eq2
    have hback_eq : index_mut_back ‹Std.I32› = sums1 := hpair_split.1
    have hj1_eq2 : j1' = j1 := hpair_split.2
    -- index_mut spec: index_mut_back i4 = sums.set j i4 (length preserved)
    -- Use the simp lemma to convert Vec.index_mut to index_mut_usize
    have hidx_simp : alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice Std.I32) sums j =
        alloc.vec.Vec.index_mut_usize sums j :=
      alloc.vec.Vec.index_mut_slice_index sums j
    rw [hidx_simp] at hpair_eq
    unfold alloc.vec.Vec.index_mut_usize at hpair_eq
    cases hidx_inner : alloc.vec.Vec.index_usize sums j with
    | ok x =>
      rw [hidx_inner] at hpair_eq
      simp only at hpair_eq
      have h1 : (x, alloc.vec.Vec.set sums j) = (i3, index_mut_back) := ok.inj hpair_eq
      have hsplit := Prod.mk.inj h1
      have hback : index_mut_back = alloc.vec.Vec.set sums j := hsplit.2.symm
      rw [hback] at hback_eq
      -- hback_eq : sums.set j ‹Std.I32› = sums1
      refine ⟨?_, ?_⟩
      · rw [← hback_eq]
        exact alloc.vec.Vec.set_length sums j _
      · refine ⟨hjn, ?_⟩
        have hequiv := Std.UScalar.add_equiv j (1#usize : Std.Usize)
        rw [hj1_eq] at hequiv
        have h1' : (1#usize : Std.Usize).val = 1 := by rfl
        have : j1'.val = j.val + 1 := by omega
        rw [← hj1_eq2]
        exact this
    | fail e => rw [hidx_inner] at hpair_eq; simp at hpair_eq
    | div => rw [hidx_inner] at hpair_eq; simp at hpair_eq
  · -- ¬ j < n: body returns done, not cont. Contradiction.
    have hjn' : ¬ j < n := hjn
    rw [if_neg hjn'] at hbody
    -- hbody : ok (done sums) = ok (cont (sums1, j1)), contradiction
    have hinj := ok.inj hbody
    cases hinj

/-- Auxiliary: optimized Left inner j-loop preserves sums length on success,
    proved by fuel induction on `n.val - j.val`. -/
theorem left_inner_jloop_len_preserved_aux
  (n : Std.Usize) (b : Slice Std.I32) (a_value : Std.I32)
  (b_row_start : Std.Usize) :
  ∀ (d : Nat) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
    (res : alloc.vec.Vec Std.I32),
    n.val - j.val ≤ d →
    symm_optimized.symm_loop0_loop1_loop0 n b sums a_value b_row_start j = ok res →
    res.length = sums.length := by
  intro d
  induction d with
  | zero =>
    intro sums j res hd hres
    have hjn : ¬ j.val < n.val := by omega
    have hjn' : ¬ j < n := hjn
    unfold symm_optimized.symm_loop0_loop1_loop0 at hres
    rw [loop_unfold] at hres
    simp only [] at hres
    unfold symm_optimized.symm_loop0_loop1_loop0.body at hres
    rw [if_neg hjn'] at hres
    simp only at hres
    have : sums = res := ok.inj hres
    rw [← this]
  | succ d' ih =>
    intro sums j res hd hres
    by_cases hjn : j.val < n.val
    · unfold symm_optimized.symm_loop0_loop1_loop0 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      cases hbody : symm_optimized.symm_loop0_loop1_loop0.body n b a_value
                    b_row_start sums j with
      | ok cf =>
        rw [hbody] at hres
        cases cf with
        | cont state =>
          obtain ⟨sums1, j1⟩ := state
          simp only at hres
          have ⟨hlen_eq, _, hj1⟩ := left_inner_jbody_cont_props n b a_value
                                     b_row_start sums j sums1 j1 hbody
          have hd' : n.val - j1.val ≤ d' := by omega
          have hrec : res.length = sums1.length :=
            ih sums1 j1 res hd' hres
          rw [hrec, hlen_eq]
        | done v =>
          simp only at hres
          have hres_v : v = res := ok.inj hres
          -- body returned done v while j < n: contradiction with our case-split
          unfold symm_optimized.symm_loop0_loop1_loop0.body at hbody
          rw [if_pos (show j < n from hjn)] at hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          simp only at hbody
          cases ok.inj hbody
      | fail e =>
        rw [hbody] at hres
        simp at hres
      | div =>
        rw [hbody] at hres
        simp at hres
    · have hjn' : ¬ j < n := hjn
      unfold symm_optimized.symm_loop0_loop1_loop0 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      unfold symm_optimized.symm_loop0_loop1_loop0.body at hres
      rw [if_neg hjn'] at hres
      simp only at hres
      rw [← ok.inj hres]

/-- Clean wrapper: optimized Left inner j-loop preserves sums length on success. -/
theorem left_inner_jloop_len_preserved
  (n : Std.Usize) (b : Slice Std.I32) (a_value : Std.I32)
  (b_row_start : Std.Usize) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
  (res : alloc.vec.Vec Std.I32)
  (hres : symm_optimized.symm_loop0_loop1_loop0 n b sums a_value b_row_start j = ok res) :
  res.length = sums.length :=
  left_inner_jloop_len_preserved_aux n b a_value b_row_start
    (n.val - j.val) sums j res (le_refl _) hres

/-- Helper: if the optimized Left middle k-loop body returns `cont (sums1, k1)`
    (active branch), then sums1.length = sums.length and k1.val = k.val + 1. -/
theorem left_middle_kbody_cont_props
  (m n : Std.Usize) (a b : Slice Std.I32)
  (a_row_start : Std.Usize) (sums : alloc.vec.Vec Std.I32) (k : Std.Usize)
  (sums1 : alloc.vec.Vec Std.I32) (k1 : Std.Usize)
  (hbody : symm_optimized.symm_loop0_loop1.body m n a b a_row_start sums k
            = ok (.cont (sums1, k1))) :
  sums1.length = sums.length ∧ ∃ (hkm : k.val < m.val), k1.val = k.val + 1 := by
  unfold symm_optimized.symm_loop0_loop1.body at hbody
  by_cases hkm : k.val < m.val
  · rw [if_pos (show k < m from hkm)] at hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨a_value, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨b_row_start, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨sums', hjloop_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨k1', hk1_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    have hinj : (ControlFlow.cont (sums', k1') : ControlFlow _ _)
                = ControlFlow.cont (sums1, k1) := ok.inj hbody
    injection hinj with hpair_eq
    have hpair_split := Prod.mk.inj hpair_eq
    have hsums_eq : sums' = sums1 := hpair_split.1
    have hk1_eq2 : k1' = k1 := hpair_split.2
    -- sums' came from inner j-loop on sums, so sums'.length = sums.length
    have hlen_inner : sums'.length = sums.length :=
      left_inner_jloop_len_preserved n b a_value b_row_start sums 0#usize sums'
        hjloop_eq
    refine ⟨?_, hkm, ?_⟩
    · rw [← hsums_eq]; exact hlen_inner
    · have hequiv := Std.UScalar.add_equiv k (1#usize : Std.Usize)
      rw [hk1_eq] at hequiv
      have h1' : (1#usize : Std.Usize).val = 1 := by rfl
      have : k1'.val = k.val + 1 := by omega
      rw [← hk1_eq2]
      exact this
  · have hkm' : ¬ k < m := hkm
    rw [if_neg hkm'] at hbody
    have hinj := ok.inj hbody
    cases hinj

/-- Auxiliary: optimized Left middle k-loop preserves sums length on success. -/
theorem left_middle_kloop_len_preserved_aux
  (m n : Std.Usize) (a b : Slice Std.I32) (a_row_start : Std.Usize) :
  ∀ (d : Nat) (sums : alloc.vec.Vec Std.I32) (k : Std.Usize)
    (res : alloc.vec.Vec Std.I32),
    m.val - k.val ≤ d →
    symm_optimized.symm_loop0_loop1 m n a b sums a_row_start k = ok res →
    res.length = sums.length := by
  intro d
  induction d with
  | zero =>
    intro sums k res hd hres
    have hkm : ¬ k.val < m.val := by omega
    have hkm' : ¬ k < m := hkm
    unfold symm_optimized.symm_loop0_loop1 at hres
    rw [loop_unfold] at hres
    simp only [] at hres
    unfold symm_optimized.symm_loop0_loop1.body at hres
    rw [if_neg hkm'] at hres
    simp only at hres
    have : sums = res := ok.inj hres
    rw [← this]
  | succ d' ih =>
    intro sums k res hd hres
    by_cases hkm : k.val < m.val
    · unfold symm_optimized.symm_loop0_loop1 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      cases hbody : symm_optimized.symm_loop0_loop1.body m n a b a_row_start sums k with
      | ok cf =>
        rw [hbody] at hres
        cases cf with
        | cont state =>
          obtain ⟨sums1, k1⟩ := state
          simp only at hres
          have ⟨hlen_eq, _, hk1⟩ := left_middle_kbody_cont_props m n a b a_row_start
                                     sums k sums1 k1 hbody
          have hd' : m.val - k1.val ≤ d' := by omega
          have hrec : res.length = sums1.length :=
            ih sums1 k1 res hd' hres
          rw [hrec, hlen_eq]
        | done v =>
          simp only at hres
          have hres_v : v = res := ok.inj hres
          unfold symm_optimized.symm_loop0_loop1.body at hbody
          rw [if_pos (show k < m from hkm)] at hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          cases ok.inj hbody
      | fail e =>
        rw [hbody] at hres
        simp at hres
      | div =>
        rw [hbody] at hres
        simp at hres
    · have hkm' : ¬ k < m := hkm
      unfold symm_optimized.symm_loop0_loop1 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      unfold symm_optimized.symm_loop0_loop1.body at hres
      rw [if_neg hkm'] at hres
      simp only at hres
      rw [← ok.inj hres]

/-- Clean wrapper: optimized Left middle k-loop preserves sums length on success. -/
theorem left_middle_kloop_len_preserved
  (m n : Std.Usize) (a b : Slice Std.I32) (a_row_start : Std.Usize)
  (sums : alloc.vec.Vec Std.I32) (k : Std.Usize)
  (res : alloc.vec.Vec Std.I32)
  (hres : symm_optimized.symm_loop0_loop1 m n a b sums a_row_start k = ok res) :
  res.length = sums.length :=
  left_middle_kloop_len_preserved_aux m n a b a_row_start
    (m.val - k.val) sums k res (le_refl _) hres

/-- Helper: if the optimized Left c-update j-loop body returns `cont (c1, j1)`
    (active branch), then c1.length = c.length and j1.val = j.val + 1. -/
theorem left_cupdate_jbody_cont_props
  (n : Std.Usize) (alpha beta : Std.I32) (sums : alloc.vec.Vec Std.I32)
  (c_row_start : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (c1 : Slice Std.I32) (j1 : Std.Usize)
  (hbody : symm_optimized.symm_loop0_loop2.body n alpha beta sums c_row_start c j
            = ok (.cont (c1, j1))) :
  c1.length = c.length ∧ ∃ (hjn : j.val < n.val), j1.val = j.val + 1 := by
  unfold symm_optimized.symm_loop0_loop2.body at hbody
  by_cases hjn : j.val < n.val
  · rw [if_pos (show j < n from hjn)] at hbody
    -- 8 steps: c_row_start + j, Vec.index, alpha*i, Slice.index_usize, beta*i2,
    --          i1 + i3, Slice.update, j + 1
    obtain ⟨index, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨i4, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨s, hupd_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨j1', hj1_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    have hinj : (ControlFlow.cont (s, j1') : ControlFlow _ _)
                = ControlFlow.cont (c1, j1) := ok.inj hbody
    injection hinj with hpair_eq
    have hpair_split := Prod.mk.inj hpair_eq
    have hs_eq : s = c1 := hpair_split.1
    have hj1_eq2 : j1' = j1 := hpair_split.2
    refine ⟨?_, hjn, ?_⟩
    · -- Slice.update preserves length
      rw [← hs_eq]
      unfold Slice.update at hupd_eq
      cases hidx_check : (c.val[index.val]? : Option Std.I32) with
      | none =>
        rw [hidx_check] at hupd_eq
        simp at hupd_eq
      | some _ =>
        rw [hidx_check] at hupd_eq
        simp only at hupd_eq
        have hs_def : (⟨c.val.set index.val i4,
                        by have := c.property; simp [*]⟩ : Slice Std.I32) = s :=
          ok.inj hupd_eq
        rw [← hs_def]
        show (c.val.set index.val i4).length = c.length
        simp
    · have hequiv := Std.UScalar.add_equiv j (1#usize : Std.Usize)
      rw [hj1_eq] at hequiv
      have h1' : (1#usize : Std.Usize).val = 1 := by rfl
      have : j1'.val = j.val + 1 := by omega
      rw [← hj1_eq2]
      exact this
  · have hjn' : ¬ j < n := hjn
    rw [if_neg hjn'] at hbody
    have hinj := ok.inj hbody
    cases hinj

/-- Auxiliary: optimized Left c-update j-loop preserves c length on success. -/
theorem left_cupdate_jloop_len_preserved_aux
  (n : Std.Usize) (alpha beta : Std.I32) (sums : alloc.vec.Vec Std.I32)
  (c_row_start : Std.Usize) :
  ∀ (d : Nat) (c : Slice Std.I32) (j : Std.Usize) (res : Slice Std.I32),
    n.val - j.val ≤ d →
    symm_optimized.symm_loop0_loop2 n alpha beta c sums c_row_start j = ok res →
    res.length = c.length := by
  intro d
  induction d with
  | zero =>
    intro c j res hd hres
    have hjn : ¬ j.val < n.val := by omega
    have hjn' : ¬ j < n := hjn
    unfold symm_optimized.symm_loop0_loop2 at hres
    rw [loop_unfold] at hres
    simp only [] at hres
    unfold symm_optimized.symm_loop0_loop2.body at hres
    rw [if_neg hjn'] at hres
    simp only at hres
    have : c = res := ok.inj hres
    rw [← this]
  | succ d' ih =>
    intro c j res hd hres
    by_cases hjn : j.val < n.val
    · unfold symm_optimized.symm_loop0_loop2 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      cases hbody : symm_optimized.symm_loop0_loop2.body n alpha beta sums
                    c_row_start c j with
      | ok cf =>
        rw [hbody] at hres
        cases cf with
        | cont state =>
          obtain ⟨c1, j1⟩ := state
          simp only at hres
          have ⟨hlen_eq, _, hj1⟩ := left_cupdate_jbody_cont_props n alpha beta
                                     sums c_row_start c j c1 j1 hbody
          have hd' : n.val - j1.val ≤ d' := by omega
          have hrec : res.length = c1.length :=
            ih c1 j1 res hd' hres
          rw [hrec, hlen_eq]
        | done v =>
          simp only at hres
          have hres_v : v = res := ok.inj hres
          unfold symm_optimized.symm_loop0_loop2.body at hbody
          rw [if_pos (show j < n from hjn)] at hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          cases ok.inj hbody
      | fail e =>
        rw [hbody] at hres
        simp at hres
      | div =>
        rw [hbody] at hres
        simp at hres
    · have hjn' : ¬ j < n := hjn
      unfold symm_optimized.symm_loop0_loop2 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      unfold symm_optimized.symm_loop0_loop2.body at hres
      rw [if_neg hjn'] at hres
      simp only at hres
      rw [← ok.inj hres]

/-- Clean wrapper: optimized Left c-update j-loop preserves c length on success. -/
theorem left_cupdate_jloop_len_preserved
  (n : Std.Usize) (alpha beta : Std.I32) (sums : alloc.vec.Vec Std.I32)
  (c_row_start : Std.Usize) (c : Slice Std.I32) (j : Std.Usize) (res : Slice Std.I32)
  (hres : symm_optimized.symm_loop0_loop2 n alpha beta c sums c_row_start j = ok res) :
  res.length = c.length :=
  left_cupdate_jloop_len_preserved_aux n alpha beta sums c_row_start
    (n.val - j.val) c j res (le_refl _) hres

/-- Result-equality length spec for zero-sums loop (Left side). Derived from
    the existing WP spec by extracting on success. -/
theorem left_zero_sums_len_preserved
  (n : Std.Usize) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
  (hlen : sums.length = n.val) (hj : j.val ≤ n.val)
  (res : alloc.vec.Vec Std.I32)
  (hres : symm_optimized.symm_loop0_loop0 n sums j = ok res) :
  res.length = sums.length := by
  have hwp := optimized_zero_sums_len n sums j hlen hj
  rw [hres] at hwp
  rw [WP.spec_ok] at hwp
  exact hwp

/-- Helper: if the optimized Left outer-i body returns `cont (c1, sums1, i1)`
    (active branch), then c1.length = c.length and i1.val = i.val + 1. -/
theorem left_outer_ibody_cont_props
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i : Std.Usize)
  (c1 : Slice Std.I32) (sums1 : alloc.vec.Vec Std.I32) (i1 : Std.Usize)
  (hsums_len : sums.length = n.val)
  (hbody : symm_optimized.symm_loop0.body m n alpha a b beta c sums i
            = ok (.cont (c1, sums1, i1))) :
  c1.length = c.length ∧ ∃ (him : i.val < m.val), i1.val = i.val + 1 := by
  unfold symm_optimized.symm_loop0.body at hbody
  by_cases him : i.val < m.val
  · rw [if_pos (show i < m from him)] at hbody
    -- Body: sums1 ← zero_sums; a_row_start ← i*m; sums2 ← middle_kloop;
    --       c_row_start ← i*n; c1 ← cupdate; i1 ← i+1; ok (cont (c1, sums2, i1))
    obtain ⟨sums_zero, hzero_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨sums_kloop, hkloop_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨c_cupd, hcupd_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨i1', hi1_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    have hinj : (ControlFlow.cont (c_cupd, sums_kloop, i1') : ControlFlow _ _)
                = ControlFlow.cont (c1, sums1, i1) := ok.inj hbody
    injection hinj with hpair_eq
    have hpair_split := Prod.mk.inj hpair_eq
    have hc_cupd_eq : c_cupd = c1 := hpair_split.1
    have hrest := Prod.mk.inj hpair_split.2
    have hi1_eq2 : i1' = i1 := hrest.2
    refine ⟨?_, him, ?_⟩
    · -- c1.length = c.length via c-update length preservation
      rw [← hc_cupd_eq]
      exact left_cupdate_jloop_len_preserved n alpha beta sums_kloop _ c 0#usize
        c_cupd hcupd_eq
    · have hequiv := Std.UScalar.add_equiv i (1#usize : Std.Usize)
      rw [hi1_eq] at hequiv
      have h1' : (1#usize : Std.Usize).val = 1 := by rfl
      have : i1'.val = i.val + 1 := by omega
      rw [← hi1_eq2]
      exact this
  · have him' : ¬ i < m := him
    rw [if_neg him'] at hbody
    have hinj := ok.inj hbody
    cases hinj

/-- Auxiliary: optimized Left outer-i loop preserves c length on success.
    Threads through `sums.length = n.val` as a loop invariant. -/
theorem left_outer_iloop_len_preserved_aux
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32) :
  ∀ (d : Nat) (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32)
    (i : Std.Usize) (res : Slice Std.I32),
    sums.length = n.val →
    m.val - i.val ≤ d →
    symm_optimized.symm_loop0 m n alpha a b beta c sums i = ok res →
    res.length = c.length := by
  intro d
  induction d with
  | zero =>
    intro c sums i res hsums_len hd hres
    have him : ¬ i.val < m.val := by omega
    have him' : ¬ i < m := him
    unfold symm_optimized.symm_loop0 at hres
    rw [loop_unfold] at hres
    simp only [] at hres
    unfold symm_optimized.symm_loop0.body at hres
    rw [if_neg him'] at hres
    simp only at hres
    have : c = res := ok.inj hres
    rw [← this]
  | succ d' ih =>
    intro c sums i res hsums_len hd hres
    by_cases him : i.val < m.val
    · unfold symm_optimized.symm_loop0 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      cases hbody : symm_optimized.symm_loop0.body m n alpha a b beta c sums i with
      | ok cf =>
        rw [hbody] at hres
        cases cf with
        | cont state =>
          obtain ⟨c1, sums1, i1⟩ := state
          simp only at hres
          have ⟨hlen_eq, _, hi1⟩ := left_outer_ibody_cont_props m n alpha beta
                                     a b c sums i c1 sums1 i1 hsums_len hbody
          have hd' : m.val - i1.val ≤ d' := by omega
          -- Need sums1.length = n.val to invoke IH
          have hsums1_len : sums1.length = n.val := by
            -- sums1 is the result of the middle k-loop, which preserves length
            unfold symm_optimized.symm_loop0.body at hbody
            rw [if_pos (show i < m from him)] at hbody
            obtain ⟨sums_zero, hzero_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
            obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
            obtain ⟨sums_kloop, hkloop_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
            obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
            obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
            obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
            have hinj : (ControlFlow.cont (_, sums_kloop, _) : ControlFlow _ _)
                        = ControlFlow.cont (c1, sums1, i1) := ok.inj hbody
            injection hinj with hpair_eq
            have hpair_split := Prod.mk.inj hpair_eq
            have hrest := Prod.mk.inj hpair_split.2
            have : sums_kloop = sums1 := hrest.1
            rw [← this]
            -- sums_kloop = middle_kloop result, has length = sums_zero.length
            have h1 : sums_kloop.length = sums_zero.length :=
              left_middle_kloop_len_preserved m n a b _ sums_zero 0#usize
                sums_kloop hkloop_eq
            have h2 : sums_zero.length = sums.length :=
              left_zero_sums_len_preserved n sums 0#usize hsums_len
                (Nat.zero_le _) sums_zero hzero_eq
            rw [h1, h2, hsums_len]
          have hrec : res.length = c1.length :=
            ih c1 sums1 i1 res hsums1_len hd' hres
          rw [hrec, hlen_eq]
        | done v =>
          simp only at hres
          have hres_v : v = res := ok.inj hres
          unfold symm_optimized.symm_loop0.body at hbody
          rw [if_pos (show i < m from him)] at hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          cases ok.inj hbody
      | fail e =>
        rw [hbody] at hres
        simp at hres
      | div =>
        rw [hbody] at hres
        simp at hres
    · have him' : ¬ i < m := him
      unfold symm_optimized.symm_loop0 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      unfold symm_optimized.symm_loop0.body at hres
      rw [if_neg him'] at hres
      simp only at hres
      rw [← ok.inj hres]

/-- Clean wrapper: optimized Left outer-i loop preserves c length on success. -/
theorem left_outer_iloop_len_preserved
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i : Std.Usize)
  (res : Slice Std.I32)
  (hsums_len : sums.length = n.val)
  (hres : symm_optimized.symm_loop0 m n alpha a b beta c sums i = ok res) :
  res.length = c.length :=
  left_outer_iloop_len_preserved_aux m n alpha beta a b
    (m.val - i.val) c sums i res hsums_len (le_refl _) hres

/-! ## Element-wise content invariants for Left side

These lemmas track how individual cells of the sums vector change across
loop iterations. They are foundational for proving the content equivalence
of the optimized Left side with the original. -/

/-- The inner j-loop body, when it returns `cont (sums1, j1)`, leaves all
    cells at indices below j unchanged (sums1[idx] = sums[idx] for idx < j). -/
theorem left_inner_jbody_preserves_prefix
  (n : Std.Usize) (b : Slice Std.I32) (a_value : Std.I32)
  (b_row_start : Std.Usize) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
  (sums1 : alloc.vec.Vec Std.I32) (j1 : Std.Usize)
  (hbody : symm_optimized.symm_loop0_loop1_loop0.body n b a_value b_row_start sums j
            = ok (.cont (sums1, j1)))
  (idx : Nat) (hidx : idx < j.val) :
  sums1.val[idx]? = sums.val[idx]? := by
  unfold symm_optimized.symm_loop0_loop1_loop0.body at hbody
  by_cases hjn : j.val < n.val
  · rw [if_pos (show j < n from hjn)] at hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    -- index_mut step
    obtain ⟨pair, hpair_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨i3, index_mut_back⟩ := pair
    obtain ⟨i4, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨j1', _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    have hinj : (ControlFlow.cont (index_mut_back i4, j1') : ControlFlow _ _)
                = ControlFlow.cont (sums1, j1) := ok.inj hbody
    injection hinj with hpair_eq2
    have hpair_split := Prod.mk.inj hpair_eq2
    have hsums1_eq : index_mut_back i4 = sums1 := hpair_split.1
    -- Get back function from index_mut spec
    have hidx_simp : alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice Std.I32) sums j =
        alloc.vec.Vec.index_mut_usize sums j :=
      alloc.vec.Vec.index_mut_slice_index sums j
    rw [hidx_simp] at hpair_eq
    unfold alloc.vec.Vec.index_mut_usize at hpair_eq
    cases hidx_inner : alloc.vec.Vec.index_usize sums j with
    | ok x =>
      rw [hidx_inner] at hpair_eq
      simp only at hpair_eq
      have h1 : (x, alloc.vec.Vec.set sums j) = (i3, index_mut_back) := ok.inj hpair_eq
      have hsplit := Prod.mk.inj h1
      have hback : index_mut_back = alloc.vec.Vec.set sums j := hsplit.2.symm
      rw [hback] at hsums1_eq
      -- hsums1_eq : sums.set j i4 = sums1
      rw [← hsums1_eq]
      -- Goal: (sums.set j i4).val[idx]? = sums.val[idx]?
      have hne : Nat.not_eq j.val idx := by
        unfold Nat.not_eq; omega
      simp [alloc.vec.Vec.set]
      rw [List.getElem?_set_neq]
      exact hne
    | fail e => rw [hidx_inner] at hpair_eq; simp at hpair_eq
    | div => rw [hidx_inner] at hpair_eq; simp at hpair_eq
  · have hjn' : ¬ j < n := hjn
    rw [if_neg hjn'] at hbody
    have hinj := ok.inj hbody
    cases hinj

/-- Auxiliary: optimized Left inner j-loop preserves cells below the starting
    index j₀ across all iterations (fuel induction). -/
theorem left_inner_jloop_preserves_prefix_aux
  (n : Std.Usize) (b : Slice Std.I32) (a_value : Std.I32)
  (b_row_start : Std.Usize) (j₀ : Std.Usize) :
  ∀ (d : Nat) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
    (res : alloc.vec.Vec Std.I32),
    j₀.val ≤ j.val →
    n.val - j.val ≤ d →
    symm_optimized.symm_loop0_loop1_loop0 n b sums a_value b_row_start j = ok res →
    (∀ idx, idx < j₀.val → res.val[idx]? = sums.val[idx]?) := by
  intro d
  induction d with
  | zero =>
    intro sums j res hj₀ hd hres idx hidx
    have hjn : ¬ j.val < n.val := by omega
    have hjn' : ¬ j < n := hjn
    unfold symm_optimized.symm_loop0_loop1_loop0 at hres
    rw [loop_unfold] at hres
    simp only [] at hres
    unfold symm_optimized.symm_loop0_loop1_loop0.body at hres
    rw [if_neg hjn'] at hres
    simp only at hres
    have : sums = res := ok.inj hres
    rw [← this]
  | succ d' ih =>
    intro sums j res hj₀ hd hres idx hidx
    by_cases hjn : j.val < n.val
    · unfold symm_optimized.symm_loop0_loop1_loop0 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      cases hbody : symm_optimized.symm_loop0_loop1_loop0.body n b a_value
                    b_row_start sums j with
      | ok cf =>
        rw [hbody] at hres
        cases cf with
        | cont state =>
          obtain ⟨sums1, j1⟩ := state
          simp only at hres
          have ⟨_, _, hj1⟩ := left_inner_jbody_cont_props n b a_value
                              b_row_start sums j sums1 j1 hbody
          have hd' : n.val - j1.val ≤ d' := by omega
          -- For the new j1, j₀ ≤ j ≤ j1
          have hj₀_j1 : j₀.val ≤ j1.val := by omega
          have hrec := ih sums1 j1 res hj₀_j1 hd' hres idx hidx
          -- For idx < j₀ ≤ j, the body's prefix-preservation also applies
          have hidx_j : idx < j.val := by omega
          have hbody_prefix := left_inner_jbody_preserves_prefix
            n b a_value b_row_start sums j sums1 j1 hbody idx hidx_j
          rw [hrec, hbody_prefix]
        | done v =>
          simp only at hres
          have : v = res := ok.inj hres
          unfold symm_optimized.symm_loop0_loop1_loop0.body at hbody
          rw [if_pos (show j < n from hjn)] at hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          cases ok.inj hbody
      | fail e =>
        rw [hbody] at hres
        simp at hres
      | div =>
        rw [hbody] at hres
        simp at hres
    · have hjn' : ¬ j < n := hjn
      unfold symm_optimized.symm_loop0_loop1_loop0 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      unfold symm_optimized.symm_loop0_loop1_loop0.body at hres
      rw [if_neg hjn'] at hres
      simp only at hres
      rw [← ok.inj hres]

/-- Clean wrapper: optimized Left inner j-loop preserves cells at indices below
    the starting j on success. -/
theorem left_inner_jloop_preserves_prefix
  (n : Std.Usize) (b : Slice Std.I32) (a_value : Std.I32)
  (b_row_start : Std.Usize) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
  (res : alloc.vec.Vec Std.I32)
  (hres : symm_optimized.symm_loop0_loop1_loop0 n b sums a_value b_row_start j = ok res)
  (idx : Nat) (hidx : idx < j.val) :
  res.val[idx]? = sums.val[idx]? :=
  left_inner_jloop_preserves_prefix_aux n b a_value b_row_start j
    (n.val - j.val) sums j res (le_refl _) (le_refl _) hres idx hidx

/-- Detailed body extraction: when the inner j-loop body returns
    `cont (sums1, j1)`, expose all intermediate computations and the
    final form `sums1 = sums.set j newv` where newv is the post-add value. -/
theorem left_inner_jbody_cont_update_form
  (n : Std.Usize) (b : Slice Std.I32) (a_value : Std.I32)
  (b_row_start : Std.Usize) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
  (sums1 : alloc.vec.Vec Std.I32) (j1 : Std.Usize)
  (hbody : symm_optimized.symm_loop0_loop1_loop0.body n b a_value b_row_start sums j
            = ok (.cont (sums1, j1))) :
  ∃ (idx : Std.Usize) (bv : Std.I32) (prod : Std.I32)
    (sums_j : Std.I32) (newv : Std.I32),
    j.val < n.val ∧
    b_row_start + j = ok idx ∧
    Slice.index_usize b idx = ok bv ∧
    a_value * bv = ok prod ∧
    alloc.vec.Vec.index_usize sums j = ok sums_j ∧
    sums_j + prod = ok newv ∧
    sums1 = alloc.vec.Vec.set sums j newv := by
  unfold symm_optimized.symm_loop0_loop1_loop0.body at hbody
  by_cases hjn : j.val < n.val
  · rw [if_pos (show j < n from hjn)] at hbody
    obtain ⟨idx, hidx_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨bv, hbv_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨prod, hprod_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨pair, hpair_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨i3, index_mut_back⟩ := pair
    obtain ⟨i4, hi4_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨j1', _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    have hinj : (ControlFlow.cont (index_mut_back i4, j1') : ControlFlow _ _)
                = ControlFlow.cont (sums1, j1) := ok.inj hbody
    injection hinj with hpair_eq2
    have hpair_split := Prod.mk.inj hpair_eq2
    have hsums1_eq : index_mut_back i4 = sums1 := hpair_split.1
    -- Extract back function from index_mut
    have hidx_simp : alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice Std.I32) sums j =
        alloc.vec.Vec.index_mut_usize sums j :=
      alloc.vec.Vec.index_mut_slice_index sums j
    rw [hidx_simp] at hpair_eq
    unfold alloc.vec.Vec.index_mut_usize at hpair_eq
    cases hidx_inner : alloc.vec.Vec.index_usize sums j with
    | ok sums_j =>
      rw [hidx_inner] at hpair_eq
      simp only at hpair_eq
      have h1 : (sums_j, alloc.vec.Vec.set sums j) = (i3, index_mut_back) :=
        ok.inj hpair_eq
      have hsplit := Prod.mk.inj h1
      have hi3_eq : i3 = sums_j := hsplit.1.symm
      have hback : index_mut_back = alloc.vec.Vec.set sums j := hsplit.2.symm
      rw [hback] at hsums1_eq
      -- hi4_eq : i3 + prod = ok i4. Substitute i3 = sums_j.
      rw [hi3_eq] at hi4_eq
      exact ⟨idx, bv, prod, sums_j, i4, hjn, hidx_eq, hbv_eq, hprod_eq,
              rfl, hi4_eq, hsums1_eq.symm⟩
    | fail e => rw [hidx_inner] at hpair_eq; simp at hpair_eq
    | div => rw [hidx_inner] at hpair_eq; simp at hpair_eq
  · have hjn' : ¬ j < n := hjn
    rw [if_neg hjn'] at hbody
    have hinj := ok.inj hbody
    cases hinj

/-- Corollary: the updated cell holds the post-add value. -/
theorem left_inner_jbody_cont_updated_cell
  (n : Std.Usize) (b : Slice Std.I32) (a_value : Std.I32)
  (b_row_start : Std.Usize) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
  (sums1 : alloc.vec.Vec Std.I32) (j1 : Std.Usize)
  (hbody : symm_optimized.symm_loop0_loop1_loop0.body n b a_value b_row_start sums j
            = ok (.cont (sums1, j1))) :
  ∃ (newv : Std.I32),
    sums1.val[j.val]? = some newv ∧
    ∃ (sums_j : Std.I32) (idx : Std.Usize) (bv : Std.I32) (prod : Std.I32),
      b_row_start + j = ok idx ∧
      Slice.index_usize b idx = ok bv ∧
      a_value * bv = ok prod ∧
      alloc.vec.Vec.index_usize sums j = ok sums_j ∧
      sums_j + prod = ok newv := by
  obtain ⟨idx, bv, prod, sums_j, newv, hjn, hidx_eq, hbv_eq, hprod_eq,
          hsums_j_eq, hi4_eq, hsums1_eq⟩ :=
    left_inner_jbody_cont_update_form n b a_value b_row_start sums j sums1 j1 hbody
  refine ⟨newv, ?_, sums_j, idx, bv, prod, hidx_eq, hbv_eq, hprod_eq, hsums_j_eq, hi4_eq⟩
  rw [hsums1_eq]
  -- Extract j.val < sums.length from the success of index_usize
  have hbound : j.val < (↑sums : List Std.I32).length := by
    have hsj := hsums_j_eq
    unfold alloc.vec.Vec.index_usize at hsj
    cases hlist_idx : (↑sums : List Std.I32)[j.val]? with
    | none =>
      simp [Slice.index_usize, hlist_idx] at hsj
    | some _ =>
      have := List.getElem?_eq_some_iff.mp hlist_idx
      exact this.1
  simp [alloc.vec.Vec.set]
  rw [List.getElem?_set_self]
  exact hbound

/-- The first-iteration cell content: if the inner j-loop starts at j with j < n
    and succeeds, then the cell at index j in the result holds the post-add value
    `sums[j] + a_value * b[b_row_start + j]`. -/
theorem left_inner_jloop_first_cell
  (n : Std.Usize) (b : Slice Std.I32) (a_value : Std.I32)
  (b_row_start : Std.Usize) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
  (res : alloc.vec.Vec Std.I32)
  (hjn : j.val < n.val)
  (hres : symm_optimized.symm_loop0_loop1_loop0 n b sums a_value b_row_start j = ok res) :
  ∃ (newv : Std.I32),
    res.val[j.val]? = some newv ∧
    ∃ (sums_j : Std.I32) (idx : Std.Usize) (bv : Std.I32) (prod : Std.I32),
      b_row_start + j = ok idx ∧
      Slice.index_usize b idx = ok bv ∧
      a_value * bv = ok prod ∧
      alloc.vec.Vec.index_usize sums j = ok sums_j ∧
      sums_j + prod = ok newv := by
  -- Unfold the loop once and analyze the body
  unfold symm_optimized.symm_loop0_loop1_loop0 at hres
  rw [loop_unfold] at hres
  simp only [] at hres
  cases hbody : symm_optimized.symm_loop0_loop1_loop0.body n b a_value b_row_start sums j with
  | ok cf =>
    rw [hbody] at hres
    cases cf with
    | cont state =>
      obtain ⟨sums1, j1⟩ := state
      simp only at hres
      -- Get body cont properties: sums1[j] = some newv, j1.val = j.val + 1
      have hbody_cell := left_inner_jbody_cont_updated_cell n b a_value b_row_start
                          sums j sums1 j1 hbody
      have ⟨_, _, hj1⟩ := left_inner_jbody_cont_props n b a_value b_row_start
                          sums j sums1 j1 hbody
      obtain ⟨newv, hsums1_at_j, sums_j, idx, bv, prod,
              hidx_eq, hbv_eq, hprod_eq, hsums_j_eq, hi4_eq⟩ := hbody_cell
      -- The rest of the loop runs from j1 = j + 1. By prefix preservation,
      -- cell j (which is below j1) is unchanged.
      have hres_loop : symm_optimized.symm_loop0_loop1_loop0 n b sums1 a_value
                       b_row_start j1 = ok res := hres
      have hj_lt_j1 : j.val < j1.val := by omega
      have hprefix := left_inner_jloop_preserves_prefix n b a_value b_row_start
                        sums1 j1 res hres_loop j.val hj_lt_j1
      -- So res.val[j.val]? = sums1.val[j.val]? = some newv
      refine ⟨newv, ?_, sums_j, idx, bv, prod, hidx_eq, hbv_eq, hprod_eq,
              hsums_j_eq, hi4_eq⟩
      rw [hprefix, hsums1_at_j]
    | done v =>
      -- body returned done with j < n: contradiction
      simp only at hres
      unfold symm_optimized.symm_loop0_loop1_loop0.body at hbody
      rw [if_pos (show j < n from hjn)] at hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      cases ok.inj hbody
  | fail e =>
    rw [hbody] at hres
    simp at hres
  | div =>
    rw [hbody] at hres
    simp at hres

/-- Aux: for any j' in [j_start, n), the cell at j' in the loop result holds
    a post-add value computed from the state of sums at that iteration. -/
theorem left_inner_jloop_each_cell_aux
  (n : Std.Usize) (b : Slice Std.I32) (a_value : Std.I32)
  (b_row_start : Std.Usize) :
  ∀ (d : Nat) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
    (res : alloc.vec.Vec Std.I32) (j' : Std.Usize),
    j.val ≤ j'.val →
    j'.val < n.val →
    n.val - j.val ≤ d →
    symm_optimized.symm_loop0_loop1_loop0 n b sums a_value b_row_start j = ok res →
    ∃ (newv : Std.I32), res.val[j'.val]? = some newv := by
  intro d
  induction d with
  | zero =>
    intro sums j res j' hj_j' hj'_n hd hres
    -- j ≥ n forces j' < n contradiction since j ≤ j'
    exfalso; omega
  | succ d' ih =>
    intro sums j res j' hj_j' hj'_n hd hres
    by_cases heq : j.val = j'.val
    · -- j' = j (first cell case): use left_inner_jloop_first_cell
      have hjn : j.val < n.val := by omega
      have ⟨newv, hres_at_j, _⟩ :=
        left_inner_jloop_first_cell n b a_value b_row_start sums j res hjn hres
      refine ⟨newv, ?_⟩
      have : j.val = j'.val := heq
      rw [← this]
      exact hres_at_j
    · -- j' > j: recurse via IH on the next iteration
      have hj_lt_j' : j.val < j'.val := by omega
      have hjn : j.val < n.val := by omega
      -- Unfold loop once
      unfold symm_optimized.symm_loop0_loop1_loop0 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      cases hbody : symm_optimized.symm_loop0_loop1_loop0.body n b a_value
                    b_row_start sums j with
      | ok cf =>
        rw [hbody] at hres
        cases cf with
        | cont state =>
          obtain ⟨sums1, j1⟩ := state
          simp only at hres
          have ⟨_, _, hj1⟩ := left_inner_jbody_cont_props n b a_value b_row_start
                                sums j sums1 j1 hbody
          -- hres : loop sums1 j1 = ok res
          -- j1.val = j.val + 1 ≤ j'.val
          have hj1_j' : j1.val ≤ j'.val := by omega
          have hd' : n.val - j1.val ≤ d' := by omega
          exact ih sums1 j1 res j' hj1_j' hj'_n hd' hres
        | done v =>
          -- body returned done with j < n: contradiction
          simp only at hres
          unfold symm_optimized.symm_loop0_loop1_loop0.body at hbody
          rw [if_pos (show j < n from hjn)] at hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          cases ok.inj hbody
      | fail e =>
        rw [hbody] at hres
        simp at hres
      | div =>
        rw [hbody] at hres
        simp at hres

/-- For any j' in [j_start, n), the cell at j' in the loop result holds
    some post-add value. -/
theorem left_inner_jloop_each_cell
  (n : Std.Usize) (b : Slice Std.I32) (a_value : Std.I32)
  (b_row_start : Std.Usize) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
  (res : alloc.vec.Vec Std.I32) (j' : Std.Usize)
  (hj_j' : j.val ≤ j'.val) (hj'_n : j'.val < n.val)
  (hres : symm_optimized.symm_loop0_loop1_loop0 n b sums a_value b_row_start j = ok res) :
  ∃ (newv : Std.I32), res.val[j'.val]? = some newv :=
  left_inner_jloop_each_cell_aux n b a_value b_row_start
    (n.val - j.val) sums j res j' hj_j' hj'_n (le_refl _) hres

/-- Strong characterization: for each j' in [j_start, n), the cell at j' in the
    final result equals the original `sums[j']` plus the product
    `a_value * b[b_row_start + j']`. Captures the full body equations using the
    ORIGINAL sums (not intermediate loop state). -/
theorem left_inner_jloop_each_cell_strong_aux
  (n : Std.Usize) (b : Slice Std.I32) (a_value : Std.I32)
  (b_row_start : Std.Usize) :
  ∀ (d : Nat) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
    (res : alloc.vec.Vec Std.I32) (j' : Std.Usize),
    j.val ≤ j'.val →
    j'.val < n.val →
    n.val - j.val ≤ d →
    symm_optimized.symm_loop0_loop1_loop0 n b sums a_value b_row_start j = ok res →
    ∃ (sums_j' : Std.I32) (idx : Std.Usize) (bv : Std.I32) (prod : Std.I32)
      (newv : Std.I32),
      sums.val[j'.val]? = some sums_j' ∧
      b_row_start + j' = ok idx ∧
      Slice.index_usize b idx = ok bv ∧
      a_value * bv = ok prod ∧
      sums_j' + prod = ok newv ∧
      res.val[j'.val]? = some newv := by
  intro d
  induction d with
  | zero =>
    intro sums j res j' hj_j' hj'_n hd hres
    exfalso; omega
  | succ d' ih =>
    intro sums j res j' hj_j' hj'_n hd hres
    by_cases heq : j.val = j'.val
    · -- First-cell case: directly use left_inner_jloop_first_cell
      have hjn : j.val < n.val := by omega
      obtain ⟨newv, hres_at_j, sums_j, idx, bv, prod, hidx_eq, hbv_eq,
              hprod_eq, hsums_j_eq, hi4_eq⟩ :=
        left_inner_jloop_first_cell n b a_value b_row_start sums j res hjn hres
      -- Need to also express: sums.val[j'.val]? = some sums_j (using j = j')
      have hsums_j_val : sums.val[j.val]? = some sums_j :=
        index_usize_eq_some _ _ _ hsums_j_eq
      -- j' = j, so b_row_start + j' = b_row_start + j = ok idx
      have hjj' : j = j' := usize_val_inj j j' heq
      refine ⟨sums_j, idx, bv, prod, newv, ?_, ?_, hbv_eq, hprod_eq, hi4_eq, ?_⟩
      · rw [← hjj']; exact hsums_j_val
      · rw [← hjj']; exact hidx_eq
      · rw [← hjj']; exact hres_at_j
    · -- j' > j: recurse via IH on next iteration
      have hj_lt_j' : j.val < j'.val := by omega
      have hjn : j.val < n.val := by omega
      unfold symm_optimized.symm_loop0_loop1_loop0 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      cases hbody : symm_optimized.symm_loop0_loop1_loop0.body n b a_value
                    b_row_start sums j with
      | ok cf =>
        rw [hbody] at hres
        cases cf with
        | cont state =>
          obtain ⟨sums1, j1⟩ := state
          simp only at hres
          have ⟨_, _, hj1⟩ := left_inner_jbody_cont_props n b a_value b_row_start
                                sums j sums1 j1 hbody
          have hj1_j' : j1.val ≤ j'.val := by omega
          have hd' : n.val - j1.val ≤ d' := by omega
          -- IH on sums1, j1
          obtain ⟨sums1_j', idx, bv, prod, newv, hsums1_at_j', hidx_eq,
                  hbv_eq, hprod_eq, hi4_eq, hres_at_j'⟩ :=
            ih sums1 j1 res j' hj1_j' hj'_n hd' hres
          -- Need to convert sums1.val[j'.val]? = some sums1_j'
          -- to sums.val[j'.val]? = some sums1_j'
          -- The body's prefix preservation says cells at idx < j are preserved,
          -- but here we need it for cells > j. The body modifies ONLY cell j,
          -- so all cells at j' ≠ j are preserved.
          have hbody_update :=
            left_inner_jbody_cont_update_form n b a_value b_row_start sums j
              sums1 j1 hbody
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsums1_eq⟩ := hbody_update
          -- hsums1_eq : sums1 = sums.set j _
          have hj_ne_j' : j.val ≠ j'.val := heq
          have hsums_at_j' : sums.val[j'.val]? = sums1.val[j'.val]? := by
            rw [hsums1_eq]
            simp [alloc.vec.Vec.set]
            rw [List.getElem?_set_neq]
            unfold Nat.not_eq; omega
          refine ⟨sums1_j', idx, bv, prod, newv, ?_, hidx_eq, hbv_eq, hprod_eq,
                  hi4_eq, hres_at_j'⟩
          rw [hsums_at_j']
          exact hsums1_at_j'
        | done v =>
          simp only at hres
          unfold symm_optimized.symm_loop0_loop1_loop0.body at hbody
          rw [if_pos (show j < n from hjn)] at hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          cases ok.inj hbody
      | fail e =>
        rw [hbody] at hres
        simp at hres
      | div =>
        rw [hbody] at hres
        simp at hres

/-- Clean wrapper. -/
theorem left_inner_jloop_each_cell_strong
  (n : Std.Usize) (b : Slice Std.I32) (a_value : Std.I32)
  (b_row_start : Std.Usize) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
  (res : alloc.vec.Vec Std.I32) (j' : Std.Usize)
  (hj_j' : j.val ≤ j'.val) (hj'_n : j'.val < n.val)
  (hres : symm_optimized.symm_loop0_loop1_loop0 n b sums a_value b_row_start j = ok res) :
  ∃ (sums_j' : Std.I32) (idx : Std.Usize) (bv : Std.I32) (prod : Std.I32)
    (newv : Std.I32),
    sums.val[j'.val]? = some sums_j' ∧
    b_row_start + j' = ok idx ∧
    Slice.index_usize b idx = ok bv ∧
    a_value * bv = ok prod ∧
    sums_j' + prod = ok newv ∧
    res.val[j'.val]? = some newv :=
  left_inner_jloop_each_cell_strong_aux n b a_value b_row_start
    (n.val - j.val) sums j res j' hj_j' hj'_n (le_refl _) hres

/-- Middle k-loop body content: when body returns `cont (sums1, k1)`, then for
    each j' < n there exist intermediate values such that sums1's cell at j'
    equals the original sums[j'] plus the one-step k-contribution
    `a[a_row_start + k] * b[k*n + j']`. -/
theorem left_middle_kbody_cont_content
  (m n : Std.Usize) (a b : Slice Std.I32)
  (a_row_start : Std.Usize) (sums : alloc.vec.Vec Std.I32) (k : Std.Usize)
  (sums1 : alloc.vec.Vec Std.I32) (k1 : Std.Usize)
  (hbody : symm_optimized.symm_loop0_loop1.body m n a b a_row_start sums k
            = ok (.cont (sums1, k1)))
  (j' : Std.Usize) (hj'_n : j'.val < n.val) :
  ∃ (sums_j' : Std.I32) (idx_a : Std.Usize) (a_value : Std.I32)
    (b_row_start : Std.Usize) (idx_b : Std.Usize) (bv : Std.I32)
    (prod : Std.I32) (newv : Std.I32),
    sums.val[j'.val]? = some sums_j' ∧
    a_row_start + k = ok idx_a ∧
    Slice.index_usize a idx_a = ok a_value ∧
    k * n = ok b_row_start ∧
    b_row_start + j' = ok idx_b ∧
    Slice.index_usize b idx_b = ok bv ∧
    a_value * bv = ok prod ∧
    sums_j' + prod = ok newv ∧
    sums1.val[j'.val]? = some newv := by
  unfold symm_optimized.symm_loop0_loop1.body at hbody
  by_cases hkm : k.val < m.val
  · rw [if_pos (show k < m from hkm)] at hbody
    obtain ⟨idx_a, hidx_a_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨a_value, ha_value_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨b_row_start, hb_rs_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨sums_inner, hinner_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨k1', hk1_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    have hinj : (ControlFlow.cont (sums_inner, k1') : ControlFlow _ _)
                = ControlFlow.cont (sums1, k1) := ok.inj hbody
    injection hinj with hpair_eq
    have hpair_split := Prod.mk.inj hpair_eq
    have hsums1_eq : sums_inner = sums1 := hpair_split.1
    -- Apply inner j-loop strong cell spec with j = 0
    have hj_le : (0#usize : Std.Usize).val ≤ j'.val := by simp
    obtain ⟨sums_j', idx_b, bv, prod, newv, hsums_at_j', hidx_b_eq, hbv_eq,
            hprod_eq, hi4_eq, hsums_inner_at_j'⟩ :=
      left_inner_jloop_each_cell_strong n b a_value b_row_start sums 0#usize
        sums_inner j' hj_le hj'_n hinner_eq
    refine ⟨sums_j', idx_a, a_value, b_row_start, idx_b, bv, prod, newv,
            hsums_at_j', hidx_a_eq, ha_value_eq, hb_rs_eq, hidx_b_eq, hbv_eq,
            hprod_eq, hi4_eq, ?_⟩
    rw [← hsums1_eq]
    exact hsums_inner_at_j'
  · have hkm' : ¬ k < m := hkm
    rw [if_neg hkm'] at hbody
    have hinj := ok.inj hbody
    cases hinj

/-- Per-step matching: if both the optimized middle k-loop body and the
    original inner k-loop body succeed with matching starting `sums[j] = sum`,
    they produce matching updated values at cell j. -/
theorem left_kbody_step_match
  (m n : Std.Usize) (a b : Slice Std.I32) (a_row_start : Std.Usize)
  (i j k : Std.Usize) (sum : Std.I32)
  (sums : alloc.vec.Vec Std.I32) (sums1 : alloc.vec.Vec Std.I32) (k1 : Std.Usize)
  (sum1 : Std.I32) (k1_orig : Std.Usize)
  (hsums_j : sums.val[j.val]? = some sum)
  (har_eq : i * m = ok a_row_start)
  (hopt_body : symm_optimized.symm_loop0_loop1.body m n a b a_row_start sums k
                = ok (.cont (sums1, k1)))
  (horig_body : symm_original.symm_loop0_loop0_loop0.body m n a b m i j sum k
                 = ok (.cont (sum1, k1_orig)))
  (hj_n : j.val < n.val) :
  sums1.val[j.val]? = some sum1 := by
  obtain ⟨sums_j_o, idx_a_o, a_value_o, b_row_start_o, idx_b_o, bv_o, prod_o, newv_o,
          hsums_at_j_o, ha_idx_o, ha_val_o, hb_rs_o, hidx_b_o, hbv_o, hprod_o,
          hnewv_o, hsums1_at_j_o⟩ :=
    left_middle_kbody_cont_content m n a b a_row_start sums k sums1 k1 hopt_body
      j hj_n
  obtain ⟨i1_orig, i2_orig, a_value_orig, i4_orig, i5_orig, b_value_orig, prod_orig,
          _hkm, hi1_orig_eq, hi2_orig_eq, ha_orig_eq, hi4_orig_eq, hi5_orig_eq,
          hb_orig_eq, hprod_orig_eq, hsum1_orig_eq, _hk1_orig⟩ :=
    original_left_kbody_cont_form m n a b m i j sum k sum1 k1_orig horig_body
  -- Step 1: sums_j_o = sum (hsums_at_j_o is already in list-lookup form)
  have hsums_j_o_eq_sum : sums_j_o = sum := by
    -- hsums_at_j_o : (↑sums)[↑j]? = some sums_j_o
    -- hsums_j      : sums.val[j.val]? = some sum
    -- These are the same expression (sums.val = ↑sums)
    have : some sums_j_o = some sum := by rw [← hsums_at_j_o]; exact hsums_j
    exact Option.some.inj this
  -- Step 2: a-indices match: i1_orig = i*m = a_row_start
  have hi1_eq_ar : i1_orig = a_row_start := by
    rw [har_eq] at hi1_orig_eq
    exact (ok.inj hi1_orig_eq).symm
  have hi2_eq_idx_a : i2_orig = idx_a_o := by
    rw [hi1_eq_ar] at hi2_orig_eq
    rw [ha_idx_o] at hi2_orig_eq
    exact (ok.inj hi2_orig_eq).symm
  have ha_eq : a_value_orig = a_value_o := by
    rw [hi2_eq_idx_a] at ha_orig_eq
    rw [ha_val_o] at ha_orig_eq
    exact (ok.inj ha_orig_eq).symm
  -- Step 3: b-indices match
  have hi4_eq_br : i4_orig = b_row_start_o := by
    rw [hb_rs_o] at hi4_orig_eq
    exact (ok.inj hi4_orig_eq).symm
  have hi5_eq_idx_b : i5_orig = idx_b_o := by
    rw [hi4_eq_br] at hi5_orig_eq
    rw [hidx_b_o] at hi5_orig_eq
    exact (ok.inj hi5_orig_eq).symm
  have hb_eq : b_value_orig = bv_o := by
    rw [hi5_eq_idx_b] at hb_orig_eq
    rw [hbv_o] at hb_orig_eq
    exact (ok.inj hb_orig_eq).symm
  -- products match
  have hprod_eq : prod_orig = prod_o := by
    rw [ha_eq, hb_eq] at hprod_orig_eq
    rw [hprod_o] at hprod_orig_eq
    exact (ok.inj hprod_orig_eq).symm
  -- outputs match
  have hnewv_eq_sum1 : newv_o = sum1 := by
    rw [hsums_j_o_eq_sum] at hnewv_o
    rw [hprod_eq] at hsum1_orig_eq
    rw [hnewv_o] at hsum1_orig_eq
    exact ok.inj hsum1_orig_eq
  rw [hsums1_at_j_o, hnewv_eq_sum1]

/-- Each cell of the middle k-loop result is populated. Follows from length
    preservation. -/
theorem left_middle_kloop_each_cell_exists
  (m n : Std.Usize) (a b : Slice Std.I32) (a_row_start : Std.Usize)
  (sums : alloc.vec.Vec Std.I32) (k : Std.Usize) (res : alloc.vec.Vec Std.I32)
  (hsums_len : sums.length = n.val)
  (hres : symm_optimized.symm_loop0_loop1 m n a b sums a_row_start k = ok res)
  (j' : Std.Usize) (hj'_n : j'.val < n.val) :
  ∃ (v : Std.I32), res.val[j'.val]? = some v := by
  have hlen : res.length = sums.length :=
    left_middle_kloop_len_preserved m n a b a_row_start sums k res hres
  have hres_len : (↑res : List Std.I32).length = n.val := by
    show res.length = n.val
    rw [hlen, hsums_len]
  cases hidx : (↑res : List Std.I32)[j'.val]? with
  | none =>
    exfalso
    rw [List.getElem?_eq_none_iff] at hidx
    omega
  | some v =>
    exact ⟨v, rfl⟩

/-- Terminal characterization: when k ≥ m, the middle k-loop immediately
    returns ok sums (no iterations performed). -/
theorem left_middle_kloop_terminal
  (m n : Std.Usize) (a b : Slice Std.I32) (a_row_start : Std.Usize)
  (sums : alloc.vec.Vec Std.I32) (k : Std.Usize)
  (hkm : ¬ k.val < m.val) :
  symm_optimized.symm_loop0_loop1 m n a b sums a_row_start k = ok sums := by
  have hkm' : ¬ k < m := hkm
  unfold symm_optimized.symm_loop0_loop1
  rw [loop_unfold]
  simp only []
  unfold symm_optimized.symm_loop0_loop1.body
  rw [if_neg hkm']

/-- One-step lift for the middle k-loop: when k < m, the loop result equals
    "first run body for one step, then run the rest of the loop from k+1
    starting with the body's output". -/
theorem left_middle_kloop_one_step
  (m n : Std.Usize) (a b : Slice Std.I32) (a_row_start : Std.Usize)
  (sums : alloc.vec.Vec Std.I32) (k : Std.Usize) (res : alloc.vec.Vec Std.I32)
  (hkm : k.val < m.val)
  (hres : symm_optimized.symm_loop0_loop1 m n a b sums a_row_start k = ok res) :
  ∃ (sums1 : alloc.vec.Vec Std.I32) (k1 : Std.Usize),
    symm_optimized.symm_loop0_loop1.body m n a b a_row_start sums k
      = ok (.cont (sums1, k1)) ∧
    symm_optimized.symm_loop0_loop1 m n a b sums1 a_row_start k1 = ok res ∧
    k1.val = k.val + 1 := by
  unfold symm_optimized.symm_loop0_loop1 at hres
  rw [loop_unfold] at hres
  simp only [] at hres
  cases hbody : symm_optimized.symm_loop0_loop1.body m n a b a_row_start sums k with
  | ok cf =>
    rw [hbody] at hres
    cases cf with
    | cont state =>
      obtain ⟨sums1, k1⟩ := state
      simp only at hres
      have ⟨_, _, hk1⟩ := left_middle_kbody_cont_props m n a b a_row_start
                            sums k sums1 k1 hbody
      refine ⟨sums1, k1, rfl, hres, hk1⟩
    | done v =>
      -- done with k < m: contradiction
      simp only at hres
      unfold symm_optimized.symm_loop0_loop1.body at hbody
      rw [if_pos (show k < m from hkm)] at hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      cases ok.inj hbody
  | fail e =>
    rw [hbody] at hres
    simp at hres
  | div =>
    rw [hbody] at hres
    simp at hres

/-- Parallel induction: optimized middle k-loop and original inner k-loop end
    with matching values at cell j (given matching start). -/
theorem left_kloop_match_aux
  (m n : Std.Usize) (a b : Slice Std.I32) (a_row_start : Std.Usize)
  (i j : Std.Usize)
  (har_eq : i * m = ok a_row_start)
  (hj_n : j.val < n.val) :
  ∀ (d : Nat) (sums : alloc.vec.Vec Std.I32) (k : Std.Usize) (sum : Std.I32)
    (sums_res : alloc.vec.Vec Std.I32) (sum_res : Std.I32),
    sums.val[j.val]? = some sum →
    m.val - k.val ≤ d →
    symm_optimized.symm_loop0_loop1 m n a b sums a_row_start k = ok sums_res →
    symm_original.symm_loop0_loop0_loop0 m n a b m i j sum k = ok sum_res →
    sums_res.val[j.val]? = some sum_res := by
  intro d
  induction d with
  | zero =>
    intro sums k sum sums_res sum_res hsums_j hd hopt horig
    have hkm : ¬ k.val < m.val := by omega
    have hterm_opt := left_middle_kloop_terminal m n a b a_row_start sums k hkm
    have hterm_orig := original_left_kloop_terminal m n a b m i j sum k hkm
    rw [hterm_opt] at hopt
    rw [hterm_orig] at horig
    have hsums_eq : sums = sums_res := ok.inj hopt
    have hsum_eq : sum = sum_res := ok.inj horig
    rw [← hsums_eq, ← hsum_eq]
    exact hsums_j
  | succ d' ih =>
    intro sums k sum sums_res sum_res hsums_j hd hopt horig
    by_cases hkm : k.val < m.val
    · obtain ⟨sums1, k1, hbody_opt, hrec_opt, hk1⟩ :=
        left_middle_kloop_one_step m n a b a_row_start sums k sums_res hkm hopt
      obtain ⟨sum1, k1_orig, hbody_orig, hk1_orig, hrec_orig⟩ :=
        original_left_kloop_one_step m n a b m i j sum k sum_res hkm horig
      have hsums1_j : sums1.val[j.val]? = some sum1 :=
        left_kbody_step_match m n a b a_row_start i j k sum sums sums1 k1
          sum1 k1_orig hsums_j har_eq hbody_opt hbody_orig hj_n
      have hd' : m.val - k1.val ≤ d' := by omega
      -- k1 = k1_orig (both equal k+1)
      have hk1_eq : k1 = k1_orig := usize_val_inj _ _ (by omega)
      rw [hk1_eq] at hrec_opt
      exact ih sums1 k1_orig sum1 sums_res sum_res hsums1_j
        (by rw [hk1_eq] at hd'; exact hd') hrec_opt hrec_orig
    · push_neg at hkm
      have hterm_opt := left_middle_kloop_terminal m n a b a_row_start sums k (by omega)
      have hterm_orig := original_left_kloop_terminal m n a b m i j sum k (by omega)
      rw [hterm_opt] at hopt
      rw [hterm_orig] at horig
      have hsums_eq : sums = sums_res := ok.inj hopt
      have hsum_eq : sum = sum_res := ok.inj horig
      rw [← hsums_eq, ← hsum_eq]
      exact hsums_j

/-- Slice extensionality: two slices with equal underlying lists are equal. -/
theorem slice_ext {α : Type u} (a b : Slice α) (h : a.val = b.val) : a = b :=
  Subtype.ext h

/-- Helper: zero_sums result has 0 at every cell j' < n. -/
theorem left_zero_sums_makes_zero
  (n : Std.Usize) (sums sums_zero : alloc.vec.Vec Std.I32)
  (hlen : sums.length = n.val)
  (hzero_eq : symm_optimized.symm_loop0_loop0 n sums 0#usize = ok sums_zero)
  (j' : Std.Usize) (hj'_n : j'.val < n.val) :
  sums_zero.val[j'.val]? = some 0#i32 := by
  have hwp := optimized_zero_sums_spec n sums 0#usize hlen (Nat.zero_le _)
  rw [hzero_eq] at hwp
  rw [WP.spec_ok] at hwp
  obtain ⟨_hlen_eq, _hprefix, hzero⟩ := hwp
  have hzero_at_j' := hzero j'.val (Nat.zero_le _) hj'_n
  -- hzero_at_j' : sums_zero.val[j'.val]?.getD default = 0#i32
  -- We need: sums_zero.val[j'.val]? = some 0#i32
  -- Since sums_zero.length = sums.length = n.val and j' < n, the cell is `some _`
  -- Then `some v.getD default = 0` means v = 0
  cases hidx : (↑sums_zero : List Std.I32)[j'.val]? with
  | none =>
    exfalso
    rw [List.getElem?_eq_none_iff] at hidx
    -- sums_zero.length = n.val and j' < n; contradiction
    have hlen_zero : sums_zero.length = n.val := by
      have : sums_zero.length = sums.length := _hlen_eq
      rw [this, hlen]
    have hrl : (↑sums_zero : List Std.I32).length = sums_zero.length := rfl
    rw [hrl, hlen_zero] at hidx
    omega
  | some v =>
    rw [hidx] at hzero_at_j'
    simp at hzero_at_j'
    rw [hzero_at_j']

/-- Clean wrapper for the loop match theorem. -/
theorem left_kloop_match
  (m n : Std.Usize) (a b : Slice Std.I32) (a_row_start : Std.Usize)
  (i j : Std.Usize) (sums : alloc.vec.Vec Std.I32) (k : Std.Usize) (sum : Std.I32)
  (sums_res : alloc.vec.Vec Std.I32) (sum_res : Std.I32)
  (har_eq : i * m = ok a_row_start)
  (hj_n : j.val < n.val)
  (hsums_j : sums.val[j.val]? = some sum)
  (hopt : symm_optimized.symm_loop0_loop1 m n a b sums a_row_start k = ok sums_res)
  (horig : symm_original.symm_loop0_loop0_loop0 m n a b m i j sum k = ok sum_res) :
  sums_res.val[j.val]? = some sum_res :=
  left_kloop_match_aux m n a b a_row_start i j har_eq hj_n
    (m.val - k.val) sums k sum sums_res sum_res hsums_j (le_refl _) hopt horig

/-- Iterated step decomposition: the middle k-loop result equals a chain of
    body applications. Specifically, if the loop succeeds from `k`, there
    exists a sequence of intermediate states (sums₀, k₀), (sums₁, k₁), …,
    (sumsₙ, kₙ) such that each successive state comes from applying the body
    to the previous state, and the final state's sums equals res. The
    sequence is bounded by `m.val - k.val`. -/
theorem left_middle_kloop_iter_decomp
  (m n : Std.Usize) (a b : Slice Std.I32) (a_row_start : Std.Usize) :
  ∀ (d : Nat) (sums : alloc.vec.Vec Std.I32) (k : Std.Usize)
    (res : alloc.vec.Vec Std.I32),
    m.val - k.val ≤ d →
    symm_optimized.symm_loop0_loop1 m n a b sums a_row_start k = ok res →
    -- Either we've already terminated (k ≥ m and res = sums),
    -- or we can decompose into a body step followed by more loop iterations.
    (k.val ≥ m.val ∧ res = sums) ∨
    (∃ (sums1 : alloc.vec.Vec Std.I32) (k1 : Std.Usize),
      k.val < m.val ∧
      symm_optimized.symm_loop0_loop1.body m n a b a_row_start sums k
        = ok (.cont (sums1, k1)) ∧
      k1.val = k.val + 1 ∧
      symm_optimized.symm_loop0_loop1 m n a b sums1 a_row_start k1 = ok res) := by
  intro d sums k res _hd hres
  by_cases hkm : k.val < m.val
  · -- Active case: use one_step
    right
    obtain ⟨sums1, k1, hbody, hrec, hk1⟩ :=
      left_middle_kloop_one_step m n a b a_row_start sums k res hkm hres
    exact ⟨sums1, k1, hkm, hbody, hk1, hrec⟩
  · -- Terminal case
    left
    push_neg at hkm
    refine ⟨hkm, ?_⟩
    have hterm := left_middle_kloop_terminal m n a b a_row_start sums k (by omega)
    rw [hterm] at hres
    exact (ok.inj hres).symm

/-- Single-iteration spec: when k < m AND k + 1 = m, the loop performs exactly
    one body iteration and returns that result. Captures the easy "last step"
    case. -/
theorem left_middle_kloop_single_iter
  (m n : Std.Usize) (a b : Slice Std.I32) (a_row_start : Std.Usize)
  (sums : alloc.vec.Vec Std.I32) (k : Std.Usize) (res : alloc.vec.Vec Std.I32)
  (hkm : k.val < m.val)
  (hk_last : k.val + 1 = m.val)
  (hres : symm_optimized.symm_loop0_loop1 m n a b sums a_row_start k = ok res) :
  ∃ (sums1 : alloc.vec.Vec Std.I32) (k1 : Std.Usize),
    symm_optimized.symm_loop0_loop1.body m n a b a_row_start sums k
      = ok (.cont (sums1, k1)) ∧
    k1.val = k.val + 1 ∧
    res = sums1 := by
  obtain ⟨sums1, k1, hbody, hrec, hk1⟩ :=
    left_middle_kloop_one_step m n a b a_row_start sums k res hkm hres
  -- k1 = k + 1 = m, so the recursive call terminates immediately
  have hk1_ge_m : k1.val ≥ m.val := by omega
  have hterm := left_middle_kloop_terminal m n a b a_row_start sums1 k1
                  (by omega)
  rw [hterm] at hrec
  refine ⟨sums1, k1, hbody, hk1, ?_⟩
  exact (ok.inj hrec).symm

/-- Two-iteration spec: when k + 2 = m, the loop performs exactly two body
    iterations chained together. Demonstrates the chaining pattern. -/
theorem left_middle_kloop_two_iter
  (m n : Std.Usize) (a b : Slice Std.I32) (a_row_start : Std.Usize)
  (sums : alloc.vec.Vec Std.I32) (k : Std.Usize) (res : alloc.vec.Vec Std.I32)
  (hkm : k.val < m.val)
  (hkm_two : k.val + 2 = m.val)
  (hres : symm_optimized.symm_loop0_loop1 m n a b sums a_row_start k = ok res) :
  ∃ (sums1 sums2 : alloc.vec.Vec Std.I32) (k1 k2 : Std.Usize),
    symm_optimized.symm_loop0_loop1.body m n a b a_row_start sums k
      = ok (.cont (sums1, k1)) ∧
    k1.val = k.val + 1 ∧
    symm_optimized.symm_loop0_loop1.body m n a b a_row_start sums1 k1
      = ok (.cont (sums2, k2)) ∧
    k2.val = k.val + 2 ∧
    res = sums2 := by
  obtain ⟨sums1, k1, hbody1, hrec1, hk1⟩ :=
    left_middle_kloop_one_step m n a b a_row_start sums k res hkm hres
  -- After one step, k1 = k + 1 < m (since k + 2 = m, so k + 1 < m)
  have hk1_lt_m : k1.val < m.val := by omega
  have hk1_last : k1.val + 1 = m.val := by omega
  obtain ⟨sums2, k2, hbody2, hk2, hres_eq⟩ :=
    left_middle_kloop_single_iter m n a b a_row_start sums1 k1 res hk1_lt_m
      hk1_last hrec1
  refine ⟨sums1, sums2, k1, k2, hbody1, hk1, hbody2, ?_, hres_eq⟩
  omega

/-- Single-iteration cell content: combining `single_iter` with body content
    gives the per-cell dot-product contribution for one k step. -/
theorem left_middle_kloop_single_iter_cell
  (m n : Std.Usize) (a b : Slice Std.I32) (a_row_start : Std.Usize)
  (sums : alloc.vec.Vec Std.I32) (k : Std.Usize) (res : alloc.vec.Vec Std.I32)
  (hkm : k.val < m.val)
  (hk_last : k.val + 1 = m.val)
  (hres : symm_optimized.symm_loop0_loop1 m n a b sums a_row_start k = ok res)
  (j' : Std.Usize) (hj'_n : j'.val < n.val) :
  ∃ (sums_j' : Std.I32) (idx_a : Std.Usize) (a_value : Std.I32)
    (b_row_start : Std.Usize) (idx_b : Std.Usize) (bv : Std.I32)
    (prod : Std.I32) (newv : Std.I32),
    sums.val[j'.val]? = some sums_j' ∧
    a_row_start + k = ok idx_a ∧
    Slice.index_usize a idx_a = ok a_value ∧
    k * n = ok b_row_start ∧
    b_row_start + j' = ok idx_b ∧
    Slice.index_usize b idx_b = ok bv ∧
    a_value * bv = ok prod ∧
    sums_j' + prod = ok newv ∧
    res.val[j'.val]? = some newv := by
  obtain ⟨sums1, k1, hbody, _, hres_eq⟩ :=
    left_middle_kloop_single_iter m n a b a_row_start sums k res hkm hk_last hres
  obtain ⟨sums_j', idx_a, a_value, b_row_start, idx_b, bv, prod, newv,
          h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    left_middle_kbody_cont_content m n a b a_row_start sums k sums1 k1 hbody j' hj'_n
  refine ⟨sums_j', idx_a, a_value, b_row_start, idx_b, bv, prod, newv,
          h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  rw [hres_eq]; exact h9

/-- General loop-invariant theorem for the middle k-loop. If P holds initially
    and is preserved by each body step (in the active branch), then P holds
    at the loop's result. Powerful tool for proving content invariants. -/
theorem left_middle_kloop_invariant_aux
  (m n : Std.Usize) (a b : Slice Std.I32) (a_row_start : Std.Usize)
  (P : alloc.vec.Vec Std.I32 → Prop)
  (hP_step : ∀ (s : alloc.vec.Vec Std.I32) (k' : Std.Usize),
    k'.val < m.val → P s →
    ∀ (s' : alloc.vec.Vec Std.I32) (k'' : Std.Usize),
      symm_optimized.symm_loop0_loop1.body m n a b a_row_start s k'
        = ok (.cont (s', k'')) → P s') :
  ∀ (d : Nat) (sums : alloc.vec.Vec Std.I32) (k : Std.Usize)
    (res : alloc.vec.Vec Std.I32),
    P sums →
    m.val - k.val ≤ d →
    symm_optimized.symm_loop0_loop1 m n a b sums a_row_start k = ok res →
    P res := by
  intro d
  induction d with
  | zero =>
    intro sums k res hP hd hres
    have hkm : ¬ k.val < m.val := by omega
    have hterm := left_middle_kloop_terminal m n a b a_row_start sums k hkm
    rw [hterm] at hres
    rw [← ok.inj hres]
    exact hP
  | succ d' ih =>
    intro sums k res hP hd hres
    by_cases hkm : k.val < m.val
    · obtain ⟨sums1, k1, hbody, hrec, hk1⟩ :=
        left_middle_kloop_one_step m n a b a_row_start sums k res hkm hres
      have hP_sums1 : P sums1 := hP_step sums k hkm hP sums1 k1 hbody
      have hd' : m.val - k1.val ≤ d' := by omega
      exact ih sums1 k1 res hP_sums1 hd' hrec
    · push_neg at hkm
      have hterm := left_middle_kloop_terminal m n a b a_row_start sums k
                      (by omega)
      rw [hterm] at hres
      rw [← ok.inj hres]
      exact hP

/-- Clean wrapper for the loop-invariant theorem. -/
theorem left_middle_kloop_invariant
  (m n : Std.Usize) (a b : Slice Std.I32) (a_row_start : Std.Usize)
  (P : alloc.vec.Vec Std.I32 → Prop)
  (sums : alloc.vec.Vec Std.I32) (k : Std.Usize) (res : alloc.vec.Vec Std.I32)
  (hP_init : P sums)
  (hP_step : ∀ (s : alloc.vec.Vec Std.I32) (k' : Std.Usize),
    k'.val < m.val → P s →
    ∀ (s' : alloc.vec.Vec Std.I32) (k'' : Std.Usize),
      symm_optimized.symm_loop0_loop1.body m n a b a_row_start s k'
        = ok (.cont (s', k'')) → P s')
  (hres : symm_optimized.symm_loop0_loop1 m n a b sums a_row_start k = ok res) :
  P res :=
  left_middle_kloop_invariant_aux m n a b a_row_start P hP_step
    (m.val - k.val) sums k res hP_init (le_refl _) hres

/-- Demonstration: re-derive length preservation via the invariant theorem. -/
theorem left_middle_kloop_len_preserved_via_inv
  (m n : Std.Usize) (a b : Slice Std.I32) (a_row_start : Std.Usize)
  (sums : alloc.vec.Vec Std.I32) (k : Std.Usize) (res : alloc.vec.Vec Std.I32)
  (hres : symm_optimized.symm_loop0_loop1 m n a b sums a_row_start k = ok res) :
  res.length = sums.length :=
  left_middle_kloop_invariant m n a b a_row_start
    (fun s => s.length = sums.length)
    sums k res
    rfl
    (fun s _ _ hP_s s' _ hbody => by
      have ⟨h, _⟩ := left_middle_kbody_cont_props m n a b a_row_start s _ s' _ hbody
      show s'.length = sums.length
      rw [h]; exact hP_s)
    hres

/-- The inner j-loop body, when it returns cont, preserves cells at indices
    ≥ n.val (since the body only `set`s the current j < n). -/
theorem left_inner_jbody_preserves_above_n
  (n : Std.Usize) (b : Slice Std.I32) (a_value : Std.I32)
  (b_row_start : Std.Usize) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
  (sums1 : alloc.vec.Vec Std.I32) (j1 : Std.Usize)
  (hbody : symm_optimized.symm_loop0_loop1_loop0.body n b a_value b_row_start sums j
            = ok (.cont (sums1, j1)))
  (idx : Nat) (hidx : n.val ≤ idx) :
  sums1.val[idx]? = sums.val[idx]? := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsums1_eq⟩ :=
    left_inner_jbody_cont_update_form n b a_value b_row_start sums j sums1 j1 hbody
  -- hsums1_eq : sums1 = sums.set j _
  -- For idx ≥ n.val and j < n.val (from body cont), j.val ≠ idx
  have ⟨_, hjn, _⟩ :=
    left_inner_jbody_cont_props n b a_value b_row_start sums j sums1 j1 hbody
  have hne : Nat.not_eq j.val idx := by
    unfold Nat.not_eq; omega
  rw [hsums1_eq]
  simp [alloc.vec.Vec.set]
  rw [List.getElem?_set_neq]
  exact hne

/-- The inner j-loop preserves cells at indices ≥ n.val (across all iterations). -/
theorem left_inner_jloop_preserves_above_n_aux
  (n : Std.Usize) (b : Slice Std.I32) (a_value : Std.I32)
  (b_row_start : Std.Usize) :
  ∀ (d : Nat) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
    (res : alloc.vec.Vec Std.I32) (idx : Nat),
    n.val - j.val ≤ d →
    n.val ≤ idx →
    symm_optimized.symm_loop0_loop1_loop0 n b sums a_value b_row_start j = ok res →
    res.val[idx]? = sums.val[idx]? := by
  intro d
  induction d with
  | zero =>
    intro sums j res idx hd hidx hres
    have hjn : ¬ j.val < n.val := by omega
    have hjn' : ¬ j < n := hjn
    unfold symm_optimized.symm_loop0_loop1_loop0 at hres
    rw [loop_unfold] at hres
    simp only [] at hres
    unfold symm_optimized.symm_loop0_loop1_loop0.body at hres
    rw [if_neg hjn'] at hres
    simp only at hres
    have : sums = res := ok.inj hres
    rw [← this]
  | succ d' ih =>
    intro sums j res idx hd hidx hres
    by_cases hjn : j.val < n.val
    · unfold symm_optimized.symm_loop0_loop1_loop0 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      cases hbody : symm_optimized.symm_loop0_loop1_loop0.body n b a_value
                    b_row_start sums j with
      | ok cf =>
        rw [hbody] at hres
        cases cf with
        | cont state =>
          obtain ⟨sums1, j1⟩ := state
          simp only at hres
          have ⟨_, _, hj1⟩ := left_inner_jbody_cont_props n b a_value b_row_start
                                sums j sums1 j1 hbody
          have hd' : n.val - j1.val ≤ d' := by omega
          have hrec := ih sums1 j1 res idx hd' hidx hres
          have hbody_above := left_inner_jbody_preserves_above_n n b a_value
                              b_row_start sums j sums1 j1 hbody idx hidx
          rw [hrec, hbody_above]
        | done v =>
          simp only at hres
          unfold symm_optimized.symm_loop0_loop1_loop0.body at hbody
          rw [if_pos (show j < n from hjn)] at hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          cases ok.inj hbody
      | fail e =>
        rw [hbody] at hres
        simp at hres
      | div =>
        rw [hbody] at hres
        simp at hres
    · have hjn' : ¬ j < n := hjn
      unfold symm_optimized.symm_loop0_loop1_loop0 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      unfold symm_optimized.symm_loop0_loop1_loop0.body at hres
      rw [if_neg hjn'] at hres
      simp only at hres
      rw [← ok.inj hres]

/-- Clean wrapper: inner j-loop preserves cells above n.val. -/
theorem left_inner_jloop_preserves_above_n
  (n : Std.Usize) (b : Slice Std.I32) (a_value : Std.I32)
  (b_row_start : Std.Usize) (sums : alloc.vec.Vec Std.I32) (j : Std.Usize)
  (res : alloc.vec.Vec Std.I32)
  (hres : symm_optimized.symm_loop0_loop1_loop0 n b sums a_value b_row_start j = ok res)
  (idx : Nat) (hidx : n.val ≤ idx) :
  res.val[idx]? = sums.val[idx]? :=
  left_inner_jloop_preserves_above_n_aux n b a_value b_row_start
    (n.val - j.val) sums j res idx (le_refl _) hidx hres

/-- The middle k-loop body, when it returns cont, preserves cells above n.val
    (since the body just runs the inner j-loop). -/
theorem left_middle_kbody_preserves_above_n
  (m n : Std.Usize) (a b : Slice Std.I32) (a_row_start : Std.Usize)
  (sums : alloc.vec.Vec Std.I32) (k : Std.Usize)
  (sums1 : alloc.vec.Vec Std.I32) (k1 : Std.Usize)
  (hbody : symm_optimized.symm_loop0_loop1.body m n a b a_row_start sums k
            = ok (.cont (sums1, k1)))
  (idx : Nat) (hidx : n.val ≤ idx) :
  sums1.val[idx]? = sums.val[idx]? := by
  unfold symm_optimized.symm_loop0_loop1.body at hbody
  by_cases hkm : k.val < m.val
  · rw [if_pos (show k < m from hkm)] at hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨a_value, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨b_row_start, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨sums_inner, hinner_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨k1', _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    have hinj : (ControlFlow.cont (sums_inner, k1') : ControlFlow _ _)
                = ControlFlow.cont (sums1, k1) := ok.inj hbody
    injection hinj with hpair_eq
    have hpair_split := Prod.mk.inj hpair_eq
    have hsums1_eq : sums_inner = sums1 := hpair_split.1
    have hinner_above := left_inner_jloop_preserves_above_n n b a_value b_row_start
                          sums 0#usize sums_inner hinner_eq idx hidx
    rw [← hsums1_eq]
    exact hinner_above
  · have hkm' : ¬ k < m := hkm
    rw [if_neg hkm'] at hbody
    have hinj := ok.inj hbody
    cases hinj

/-- One-step decomposition for the outer i-loop: when i < m and loop succeeds,
    there's a body step (yielding cont (c1, sums1, i1)) followed by the rest. -/
theorem left_outer_iloop_one_step
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i : Std.Usize)
  (res : Slice Std.I32)
  (him : i.val < m.val)
  (hres : symm_optimized.symm_loop0 m n alpha a b beta c sums i = ok res) :
  ∃ (c1 : Slice Std.I32) (sums1 : alloc.vec.Vec Std.I32) (i1 : Std.Usize),
    symm_optimized.symm_loop0.body m n alpha a b beta c sums i
      = ok (.cont (c1, sums1, i1)) ∧
    i1.val = i.val + 1 ∧
    symm_optimized.symm_loop0 m n alpha a b beta c1 sums1 i1 = ok res := by
  unfold symm_optimized.symm_loop0 at hres
  rw [loop_unfold] at hres
  simp only [] at hres
  cases hbody : symm_optimized.symm_loop0.body m n alpha a b beta c sums i with
  | ok cf =>
    rw [hbody] at hres
    cases cf with
    | cont state =>
      obtain ⟨c1, sums1, i1⟩ := state
      simp only at hres
      -- Need to extract i1.val = i.val + 1
      have hi1 : i1.val = i.val + 1 := by
        unfold symm_optimized.symm_loop0.body at hbody
        rw [if_pos (show i < m from him)] at hbody
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨i1', hi1_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        have hinj : (ControlFlow.cont (_, _, i1') : ControlFlow _ _)
                    = ControlFlow.cont (c1, sums1, i1) := ok.inj hbody
        injection hinj with hpair
        have hsplit1 := Prod.mk.inj hpair
        have hsplit2 := Prod.mk.inj hsplit1.2
        have : i1' = i1 := hsplit2.2
        have hequiv := Std.UScalar.add_equiv i (1#usize : Std.Usize)
        rw [hi1_eq] at hequiv
        have h1 : (1#usize : Std.Usize).val = 1 := by rfl
        rw [← this]
        omega
      exact ⟨c1, sums1, i1, rfl, hi1, hres⟩
    | done v =>
      simp only at hres
      unfold symm_optimized.symm_loop0.body at hbody
      rw [if_pos (show i < m from him)] at hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      cases ok.inj hbody
  | fail e =>
    rw [hbody] at hres
    simp at hres
  | div =>
    rw [hbody] at hres
    simp at hres

/-- The outer i-loop returns ok c immediately when i ≥ m (terminal). -/
theorem left_outer_iloop_terminal
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i : Std.Usize)
  (him : ¬ i.val < m.val) :
  symm_optimized.symm_loop0 m n alpha a b beta c sums i = ok c := by
  have him' : ¬ i < m := him
  unfold symm_optimized.symm_loop0
  rw [loop_unfold]
  simp only []
  unfold symm_optimized.symm_loop0.body
  rw [if_neg him']

/-- General loop-invariant theorem for the outer i-loop. Requires `sums.length = n.val`
    as a loop-stable assumption; in our application this is always the case. -/
theorem left_outer_iloop_invariant_aux
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (P : Slice Std.I32 → Prop)
  (hP_step : ∀ (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i : Std.Usize),
    sums.length = n.val →
    i.val < m.val → P c →
    ∀ (c' : Slice Std.I32) (sums' : alloc.vec.Vec Std.I32) (i' : Std.Usize),
      symm_optimized.symm_loop0.body m n alpha a b beta c sums i
        = ok (.cont (c', sums', i')) → P c') :
  ∀ (d : Nat) (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i : Std.Usize)
    (res : Slice Std.I32),
    P c →
    sums.length = n.val →
    m.val - i.val ≤ d →
    symm_optimized.symm_loop0 m n alpha a b beta c sums i = ok res →
    P res := by
  intro d
  induction d with
  | zero =>
    intro c sums i res hP hsums_len hd hres
    have him : ¬ i.val < m.val := by omega
    have hterm := left_outer_iloop_terminal m n alpha beta a b c sums i him
    rw [hterm] at hres
    rw [← ok.inj hres]
    exact hP
  | succ d' ih =>
    intro c sums i res hP hsums_len hd hres
    by_cases him : i.val < m.val
    · obtain ⟨c1, sums1, i1, hbody, hi1, hrec⟩ :=
        left_outer_iloop_one_step m n alpha beta a b c sums i res him hres
      have hP_c1 : P c1 := hP_step c sums i hsums_len him hP c1 sums1 i1 hbody
      -- We need sums1.length = n.val to recurse. Use body cont props.
      have hsums1_len : sums1.length = n.val := by
        have ⟨_, _, _⟩ := left_outer_ibody_cont_props m n alpha beta a b c sums i
                            c1 sums1 i1 hsums_len hbody
        -- sums1 = sums_kloop (middle_kloop result on sums_zero (zero of sums))
        unfold symm_optimized.symm_loop0.body at hbody
        rw [if_pos (show i < m from him)] at hbody
        obtain ⟨sums_zero, hzero_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨sums_kloop, hkloop_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        have hinj : (ControlFlow.cont (_, sums_kloop, _) : ControlFlow _ _)
                    = ControlFlow.cont (c1, sums1, i1) := ok.inj hbody
        injection hinj with hpair
        have hsplit1 := Prod.mk.inj hpair
        have hsplit2 := Prod.mk.inj hsplit1.2
        have : sums_kloop = sums1 := hsplit2.1
        rw [← this]
        have h1 : sums_kloop.length = sums_zero.length :=
          left_middle_kloop_len_preserved m n a b _ sums_zero 0#usize
            sums_kloop hkloop_eq
        have h2 : sums_zero.length = sums.length :=
          left_zero_sums_len_preserved n sums 0#usize hsums_len
            (Nat.zero_le _) sums_zero hzero_eq
        rw [h1, h2, hsums_len]
      have hd' : m.val - i1.val ≤ d' := by omega
      exact ih c1 sums1 i1 res hP_c1 hsums1_len hd' hrec
    · push_neg at him
      have hterm := left_outer_iloop_terminal m n alpha beta a b c sums i
                      (by omega)
      rw [hterm] at hres
      rw [← ok.inj hres]
      exact hP

/-- Clean wrapper for outer i-loop invariant. -/
theorem left_outer_iloop_invariant
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (P : Slice Std.I32 → Prop)
  (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i : Std.Usize)
  (res : Slice Std.I32)
  (hP_init : P c)
  (hsums_len : sums.length = n.val)
  (hP_step : ∀ (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i : Std.Usize),
    sums.length = n.val →
    i.val < m.val → P c →
    ∀ (c' : Slice Std.I32) (sums' : alloc.vec.Vec Std.I32) (i' : Std.Usize),
      symm_optimized.symm_loop0.body m n alpha a b beta c sums i
        = ok (.cont (c', sums', i')) → P c')
  (hres : symm_optimized.symm_loop0 m n alpha a b beta c sums i = ok res) :
  P res :=
  left_outer_iloop_invariant_aux m n alpha beta a b P hP_step
    (m.val - i.val) c sums i res hP_init hsums_len (le_refl _) hres

/-- Re-derive c.length preservation via the outer-i invariant theorem. -/
theorem left_outer_iloop_len_preserved_via_inv
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i : Std.Usize)
  (res : Slice Std.I32)
  (hsums_len : sums.length = n.val)
  (hres : symm_optimized.symm_loop0 m n alpha a b beta c sums i = ok res) :
  res.length = c.length :=
  left_outer_iloop_invariant m n alpha beta a b
    (fun c' => c'.length = c.length)
    c sums i res
    rfl
    hsums_len
    (fun c' sums' i' hsums'_len _ hP_c' c'' sums'' i'' hbody => by
      show c''.length = c.length
      have ⟨hlen_eq, _, _⟩ := left_outer_ibody_cont_props m n alpha beta a b
                                c' sums' i' c'' sums'' i'' hsums'_len hbody
      rw [hlen_eq]
      exact hP_c')
    hres

/-- The c-update body, when it returns cont, preserves cells at indices
    outside the row range `[c_row_start, c_row_start + n)`. -/
theorem left_cupdate_jbody_preserves_outside_row
  (n : Std.Usize) (alpha beta : Std.I32) (sums : alloc.vec.Vec Std.I32)
  (c_row_start : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (c1 : Slice Std.I32) (j1 : Std.Usize)
  (hbody : symm_optimized.symm_loop0_loop2.body n alpha beta sums c_row_start c j
            = ok (.cont (c1, j1)))
  (idx : Nat) (hidx_out : idx < c_row_start.val ∨ c_row_start.val + n.val ≤ idx) :
  c1.val[idx]? = c.val[idx]? := by
  unfold symm_optimized.symm_loop0_loop2.body at hbody
  by_cases hjn : j.val < n.val
  · rw [if_pos (show j < n from hjn)] at hbody
    -- 8 steps; the 7th is `let s ← Slice.update c index i4`, the 8th is `j+1`.
    obtain ⟨index, hindex_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨i4, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨s, hupd_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    have hinj : (ControlFlow.cont (s, _) : ControlFlow _ _)
                = ControlFlow.cont (c1, j1) := ok.inj hbody
    injection hinj with hpair
    have hs_c1 : s = c1 := (Prod.mk.inj hpair).1
    -- Derive index.val = c_row_start.val + j.val from the add
    have hindex_val : index.val = c_row_start.val + j.val := by
      have hequiv := Std.UScalar.add_equiv c_row_start j
      rw [hindex_eq] at hequiv
      omega
    -- Now show s.val[idx]? = c.val[idx]? using Slice.update spec
    rw [← hs_c1]
    unfold Slice.update at hupd_eq
    cases hidx_check : (c.val[index.val]? : Option Std.I32) with
    | none =>
      rw [hidx_check] at hupd_eq
      simp at hupd_eq
    | some _ =>
      rw [hidx_check] at hupd_eq
      simp only at hupd_eq
      have hs_def : (⟨c.val.set index.val i4,
                      by have := c.property; simp [*]⟩ : Slice Std.I32) = s :=
        ok.inj hupd_eq
      rw [← hs_def]
      show (c.val.set index.val i4)[idx]? = c.val[idx]?
      have hne : Nat.not_eq index.val idx := by
        unfold Nat.not_eq
        -- hindex_val + hjn + hidx_out give idx ≠ index.val
        rcases hidx_out with h | h
        · -- idx < c_row_start.val ≤ index.val (since j ≥ 0)
          omega
        · -- c_row_start.val + n.val ≤ idx, index.val < c_row_start.val + n.val
          omega
      rw [List.getElem?_set_neq]
      exact hne
  · have hjn' : ¬ j < n := hjn
    rw [if_neg hjn'] at hbody
    have hinj := ok.inj hbody
    cases hinj

/-- The c-update loop preserves cells outside the row range. Fuel induction. -/
theorem left_cupdate_jloop_preserves_outside_row_aux
  (n : Std.Usize) (alpha beta : Std.I32) (sums : alloc.vec.Vec Std.I32)
  (c_row_start : Std.Usize) :
  ∀ (d : Nat) (c : Slice Std.I32) (j : Std.Usize) (res : Slice Std.I32) (idx : Nat),
    n.val - j.val ≤ d →
    (idx < c_row_start.val ∨ c_row_start.val + n.val ≤ idx) →
    symm_optimized.symm_loop0_loop2 n alpha beta c sums c_row_start j = ok res →
    res.val[idx]? = c.val[idx]? := by
  intro d
  induction d with
  | zero =>
    intro c j res idx hd hout hres
    have hjn : ¬ j.val < n.val := by omega
    have hjn' : ¬ j < n := hjn
    unfold symm_optimized.symm_loop0_loop2 at hres
    rw [loop_unfold] at hres
    simp only [] at hres
    unfold symm_optimized.symm_loop0_loop2.body at hres
    rw [if_neg hjn'] at hres
    simp only at hres
    have : c = res := ok.inj hres
    rw [← this]
  | succ d' ih =>
    intro c j res idx hd hout hres
    by_cases hjn : j.val < n.val
    · unfold symm_optimized.symm_loop0_loop2 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      cases hbody : symm_optimized.symm_loop0_loop2.body n alpha beta sums
                    c_row_start c j with
      | ok cf =>
        rw [hbody] at hres
        cases cf with
        | cont state =>
          obtain ⟨c1, j1⟩ := state
          simp only at hres
          have ⟨_, _, hj1⟩ := left_cupdate_jbody_cont_props n alpha beta sums
                                c_row_start c j c1 j1 hbody
          have hd' : n.val - j1.val ≤ d' := by omega
          have hrec := ih c1 j1 res idx hd' hout hres
          have hbody_out := left_cupdate_jbody_preserves_outside_row n alpha beta
                              sums c_row_start c j c1 j1 hbody idx hout
          rw [hrec, hbody_out]
        | done v =>
          simp only at hres
          unfold symm_optimized.symm_loop0_loop2.body at hbody
          rw [if_pos (show j < n from hjn)] at hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          cases ok.inj hbody
      | fail e => rw [hbody] at hres; simp at hres
      | div => rw [hbody] at hres; simp at hres
    · have hjn' : ¬ j < n := hjn
      unfold symm_optimized.symm_loop0_loop2 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      unfold symm_optimized.symm_loop0_loop2.body at hres
      rw [if_neg hjn'] at hres
      simp only at hres
      rw [← ok.inj hres]

/-- Clean wrapper: c-update loop preserves cells outside the row range. -/
theorem left_cupdate_jloop_preserves_outside_row
  (n : Std.Usize) (alpha beta : Std.I32) (sums : alloc.vec.Vec Std.I32)
  (c_row_start : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (res : Slice Std.I32)
  (hres : symm_optimized.symm_loop0_loop2 n alpha beta c sums c_row_start j = ok res)
  (idx : Nat) (hout : idx < c_row_start.val ∨ c_row_start.val + n.val ≤ idx) :
  res.val[idx]? = c.val[idx]? :=
  left_cupdate_jloop_preserves_outside_row_aux n alpha beta sums c_row_start
    (n.val - j.val) c j res idx (le_refl _) hout hres

/-- Detailed body extraction for the c-update loop: when body returns
    `cont (c1, j1)`, expose all intermediate computations and the final form
    `c1 = c.set idx newv`. -/
theorem left_cupdate_jbody_cont_update_form
  (n : Std.Usize) (alpha beta : Std.I32) (sums : alloc.vec.Vec Std.I32)
  (c_row_start : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (c1 : Slice Std.I32) (j1 : Std.Usize)
  (hbody : symm_optimized.symm_loop0_loop2.body n alpha beta sums c_row_start c j
            = ok (.cont (c1, j1))) :
  ∃ (idx : Std.Usize) (sums_j : Std.I32) (alpha_s : Std.I32)
    (c_old : Std.I32) (beta_c : Std.I32) (newv : Std.I32),
    j.val < n.val ∧
    c_row_start + j = ok idx ∧
    alloc.vec.Vec.index_usize sums j = ok sums_j ∧
    alpha * sums_j = ok alpha_s ∧
    Slice.index_usize c idx = ok c_old ∧
    beta * c_old = ok beta_c ∧
    alpha_s + beta_c = ok newv ∧
    c1.val.length = c.val.length ∧
    c1.val[idx.val]? = some newv ∧
    c1.val = c.val.set idx.val newv := by
  unfold symm_optimized.symm_loop0_loop2.body at hbody
  by_cases hjn : j.val < n.val
  · rw [if_pos (show j < n from hjn)] at hbody
    -- 8 steps
    obtain ⟨idx, hidx_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨sums_j, hsums_j_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    -- Note: sums lookup uses Vec.index, not index_usize directly
    -- Let's see; the body uses `alloc.vec.Vec.index ... sums j` which should
    -- simplify to index_usize via simp lemmas
    obtain ⟨alpha_s, halpha_s_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨c_old, hc_old_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨beta_c, hbeta_c_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨newv, hnewv_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨s, hupd_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    have hinj : (ControlFlow.cont (s, _) : ControlFlow _ _)
                = ControlFlow.cont (c1, j1) := ok.inj hbody
    injection hinj with hpair
    have hs_c1 : s = c1 := (Prod.mk.inj hpair).1
    -- Slice.update: s = c.set idx newv, c1.length = c.length, c1[idx] = some newv
    unfold Slice.update at hupd_eq
    cases hidx_check : (c.val[idx.val]? : Option Std.I32) with
    | none =>
      rw [hidx_check] at hupd_eq
      simp at hupd_eq
    | some _ =>
      rw [hidx_check] at hupd_eq
      simp only at hupd_eq
      have hs_def : (⟨c.val.set idx.val newv,
                      by have := c.property; simp [*]⟩ : Slice Std.I32) = s :=
        ok.inj hupd_eq
      -- Now `c1 = ⟨c.val.set idx.val newv, _⟩` via hs_c1
      have hbound : idx.val < c.val.length :=
        (List.getElem?_eq_some_iff.mp hidx_check).1
      have hc1_val : c1.val = c.val.set idx.val newv := by
        rw [← hs_c1, ← hs_def]
      -- Need: sums lookup as index_usize. The body uses `Vec.index (SliceIndexUsizeSlice) sums j`
      -- which reduces to index_usize via the simp lemma `Vec.index_slice_index`.
      -- But the obtain pattern matched the original form. Need to bridge.
      -- Actually the bind chain works with whatever form. The bound value
      -- `sums_j` came from that step's success.
      -- For our existential, we want `index_usize sums j = ok sums_j`. We need
      -- to convert from `Vec.index (SliceIndexUsizeSlice) sums j = ok sums_j`.
      have hsj_conv : alloc.vec.Vec.index_usize sums j = ok sums_j := by
        have hsimp := alloc.vec.Vec.index_slice_index sums j
        rw [hsimp] at hsums_j_eq
        exact hsums_j_eq
      refine ⟨idx, sums_j, alpha_s, c_old, beta_c, newv,
              hjn, hidx_eq, hsj_conv, halpha_s_eq, hc_old_eq, hbeta_c_eq, hnewv_eq,
              ?_, ?_, hc1_val⟩
      · rw [hc1_val]; simp
      · rw [hc1_val]
        rw [List.getElem?_set_self]
        exact hbound
  · have hjn' : ¬ j < n := hjn
    rw [if_neg hjn'] at hbody
    have hinj := ok.inj hbody
    cases hinj

/-- The c-update body preserves cells at indices below `c_row_start + j`
    (since the body only modifies index = c_row_start + j). -/
theorem left_cupdate_jbody_preserves_below
  (n : Std.Usize) (alpha beta : Std.I32) (sums : alloc.vec.Vec Std.I32)
  (c_row_start : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (c1 : Slice Std.I32) (j1 : Std.Usize)
  (hbody : symm_optimized.symm_loop0_loop2.body n alpha beta sums c_row_start c j
            = ok (.cont (c1, j1)))
  (idx : Nat) (hidx : idx < c_row_start.val + j.val) :
  c1.val[idx]? = c.val[idx]? := by
  -- Use the form theorem to get index = c_row_start + j, and idx < c_row_start + j
  -- means idx ≠ index, so set preserves
  obtain ⟨index, _, _, _, _, _, _, hidx_eq, _, _, _, _, _, _, _, _⟩ :=
    left_cupdate_jbody_cont_update_form n alpha beta sums c_row_start c j c1 j1 hbody
  have hindex_val : index.val = c_row_start.val + j.val := by
    have hequiv := Std.UScalar.add_equiv c_row_start j
    rw [hidx_eq] at hequiv
    omega
  -- Direct from set_neq
  unfold symm_optimized.symm_loop0_loop2.body at hbody
  -- Re-extract to get the actual structural fact
  have ⟨_, _, hj1⟩ := left_cupdate_jbody_cont_props n alpha beta sums c_row_start
                        c j c1 j1 hbody
  -- Use preserves_outside_row: we need idx ∉ [c_row_start, c_row_start + n).
  -- But idx might be ≥ c_row_start. So use a direct argument.
  -- Re-do the bind chain to expose the set
  rw [if_pos (show j < n from by omega)] at hbody
  obtain ⟨index', hidx_eq', hbody⟩ := do_eq_ok_extract _ _ _ hbody
  obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
  obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
  obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
  obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
  obtain ⟨i4, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
  obtain ⟨s, hupd_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
  obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
  have hinj : (ControlFlow.cont (s, _) : ControlFlow _ _)
              = ControlFlow.cont (c1, j1) := ok.inj hbody
  injection hinj with hpair
  have hs_c1 : s = c1 := (Prod.mk.inj hpair).1
  have hindex'_val : index'.val = c_row_start.val + j.val := by
    have hequiv := Std.UScalar.add_equiv c_row_start j
    rw [hidx_eq'] at hequiv
    omega
  unfold Slice.update at hupd_eq
  cases hidx_check : (c.val[index'.val]? : Option Std.I32) with
  | none => rw [hidx_check] at hupd_eq; simp at hupd_eq
  | some _ =>
    rw [hidx_check] at hupd_eq
    simp only at hupd_eq
    have hs_def : (⟨c.val.set index'.val i4,
                    by have := c.property; simp [*]⟩ : Slice Std.I32) = s :=
      ok.inj hupd_eq
    rw [← hs_c1, ← hs_def]
    show (c.val.set index'.val i4)[idx]? = c.val[idx]?
    have hne : Nat.not_eq index'.val idx := by
      unfold Nat.not_eq; omega
    rw [List.getElem?_set_neq]
    exact hne

/-- The c-update loop preserves cells at indices below `c_row_start + j_start`
    (where j_start is the loop's starting index). -/
theorem left_cupdate_jloop_preserves_below_aux
  (n : Std.Usize) (alpha beta : Std.I32) (sums : alloc.vec.Vec Std.I32)
  (c_row_start j_start : Std.Usize) :
  ∀ (d : Nat) (c : Slice Std.I32) (j : Std.Usize) (res : Slice Std.I32) (idx : Nat),
    j_start.val ≤ j.val →
    idx < c_row_start.val + j_start.val →
    n.val - j.val ≤ d →
    symm_optimized.symm_loop0_loop2 n alpha beta c sums c_row_start j = ok res →
    res.val[idx]? = c.val[idx]? := by
  intro d
  induction d with
  | zero =>
    intro c j res idx hj_start hidx hd hres
    have hjn : ¬ j.val < n.val := by omega
    have hjn' : ¬ j < n := hjn
    unfold symm_optimized.symm_loop0_loop2 at hres
    rw [loop_unfold] at hres
    simp only [] at hres
    unfold symm_optimized.symm_loop0_loop2.body at hres
    rw [if_neg hjn'] at hres
    simp only at hres
    have : c = res := ok.inj hres
    rw [← this]
  | succ d' ih =>
    intro c j res idx hj_start hidx hd hres
    by_cases hjn : j.val < n.val
    · unfold symm_optimized.symm_loop0_loop2 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      cases hbody : symm_optimized.symm_loop0_loop2.body n alpha beta sums
                    c_row_start c j with
      | ok cf =>
        rw [hbody] at hres
        cases cf with
        | cont state =>
          obtain ⟨c1, j1⟩ := state
          simp only at hres
          have ⟨_, _, hj1⟩ := left_cupdate_jbody_cont_props n alpha beta sums
                                c_row_start c j c1 j1 hbody
          have hj1_ge : j_start.val ≤ j1.val := by omega
          have hd' : n.val - j1.val ≤ d' := by omega
          have hrec := ih c1 j1 res idx hj1_ge hidx hd' hres
          have hbody_pres := left_cupdate_jbody_preserves_below n alpha beta sums
                              c_row_start c j c1 j1 hbody idx (by omega)
          rw [hrec, hbody_pres]
        | done v =>
          simp only at hres
          unfold symm_optimized.symm_loop0_loop2.body at hbody
          rw [if_pos (show j < n from hjn)] at hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          cases ok.inj hbody
      | fail e => rw [hbody] at hres; simp at hres
      | div => rw [hbody] at hres; simp at hres
    · have hjn' : ¬ j < n := hjn
      unfold symm_optimized.symm_loop0_loop2 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      unfold symm_optimized.symm_loop0_loop2.body at hres
      rw [if_neg hjn'] at hres
      simp only at hres
      rw [← ok.inj hres]

/-- Clean wrapper: c-update loop preserves cells below `c_row_start + j`. -/
theorem left_cupdate_jloop_preserves_below
  (n : Std.Usize) (alpha beta : Std.I32) (sums : alloc.vec.Vec Std.I32)
  (c_row_start : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (res : Slice Std.I32)
  (hres : symm_optimized.symm_loop0_loop2 n alpha beta c sums c_row_start j = ok res)
  (idx : Nat) (hidx : idx < c_row_start.val + j.val) :
  res.val[idx]? = c.val[idx]? :=
  left_cupdate_jloop_preserves_below_aux n alpha beta sums c_row_start j
    (n.val - j.val) c j res idx (le_refl _) hidx (le_refl _) hres

/-- First-iteration cell content for the c-update loop: if the loop starts at
    j with j < n and succeeds, the cell at index `c_row_start + j` in the
    result holds the post-update value `alpha * sums[j] + beta * c[c_row_start + j]`. -/
theorem left_cupdate_jloop_first_cell
  (n : Std.Usize) (alpha beta : Std.I32) (sums : alloc.vec.Vec Std.I32)
  (c_row_start : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (res : Slice Std.I32)
  (hjn : j.val < n.val)
  (hres : symm_optimized.symm_loop0_loop2 n alpha beta c sums c_row_start j = ok res) :
  ∃ (idx : Std.Usize) (sums_j : Std.I32) (alpha_s : Std.I32)
    (c_old : Std.I32) (beta_c : Std.I32) (newv : Std.I32),
    c_row_start + j = ok idx ∧
    alloc.vec.Vec.index_usize sums j = ok sums_j ∧
    alpha * sums_j = ok alpha_s ∧
    Slice.index_usize c idx = ok c_old ∧
    beta * c_old = ok beta_c ∧
    alpha_s + beta_c = ok newv ∧
    res.val[idx.val]? = some newv := by
  unfold symm_optimized.symm_loop0_loop2 at hres
  rw [loop_unfold] at hres
  simp only [] at hres
  cases hbody : symm_optimized.symm_loop0_loop2.body n alpha beta sums c_row_start
                  c j with
  | ok cf =>
    rw [hbody] at hres
    cases cf with
    | cont state =>
      obtain ⟨c1, j1⟩ := state
      simp only at hres
      -- Get body form
      obtain ⟨idx, sums_j, alpha_s, c_old, beta_c, newv,
              _, hidx_eq, hsj_eq, halpha_s_eq, hc_old_eq, hbeta_c_eq,
              hnewv_eq, _, hc1_at_idx, _⟩ :=
        left_cupdate_jbody_cont_update_form n alpha beta sums c_row_start c j c1 j1 hbody
      -- Body successor: j1.val = j.val + 1
      have ⟨_, _, hj1⟩ := left_cupdate_jbody_cont_props n alpha beta sums
                            c_row_start c j c1 j1 hbody
      -- The rest of the loop preserves cell at idx since idx = c_row_start + j
      -- < c_row_start + j + 1 = c_row_start + j1.val
      have hres_loop : symm_optimized.symm_loop0_loop2 n alpha beta c1 sums
                       c_row_start j1 = ok res := hres
      have hidx_val : idx.val = c_row_start.val + j.val := by
        have hequiv := Std.UScalar.add_equiv c_row_start j
        rw [hidx_eq] at hequiv
        omega
      have hidx_below : idx.val < c_row_start.val + j1.val := by omega
      have hres_at_idx := left_cupdate_jloop_preserves_below n alpha beta sums
                            c_row_start c1 j1 res hres_loop idx.val hidx_below
      refine ⟨idx, sums_j, alpha_s, c_old, beta_c, newv,
              hidx_eq, hsj_eq, halpha_s_eq, hc_old_eq, hbeta_c_eq, hnewv_eq, ?_⟩
      rw [hres_at_idx]; exact hc1_at_idx
    | done v =>
      -- done with j < n: contradiction
      simp only at hres
      unfold symm_optimized.symm_loop0_loop2.body at hbody
      rw [if_pos (show j < n from hjn)] at hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
      cases ok.inj hbody
  | fail e => rw [hbody] at hres; simp at hres
  | div => rw [hbody] at hres; simp at hres

/-- Strong each-cell theorem for the c-update loop: for any `j'` in
    `[j_start, n)`, the result's cell at `c_row_start + j'` equals
    `alpha * sums[j'] + beta * c[c_row_start + j']` using the ORIGINAL c. -/
theorem left_cupdate_jloop_each_cell_strong_aux
  (n : Std.Usize) (alpha beta : Std.I32) (sums : alloc.vec.Vec Std.I32)
  (c_row_start : Std.Usize) :
  ∀ (d : Nat) (c : Slice Std.I32) (j : Std.Usize) (res : Slice Std.I32)
    (j' : Std.Usize),
    j.val ≤ j'.val →
    j'.val < n.val →
    n.val - j.val ≤ d →
    symm_optimized.symm_loop0_loop2 n alpha beta c sums c_row_start j = ok res →
    ∃ (idx : Std.Usize) (sums_j : Std.I32) (alpha_s : Std.I32)
      (c_old : Std.I32) (beta_c : Std.I32) (newv : Std.I32),
      c_row_start + j' = ok idx ∧
      alloc.vec.Vec.index_usize sums j' = ok sums_j ∧
      alpha * sums_j = ok alpha_s ∧
      Slice.index_usize c idx = ok c_old ∧
      beta * c_old = ok beta_c ∧
      alpha_s + beta_c = ok newv ∧
      res.val[idx.val]? = some newv := by
  intro d
  induction d with
  | zero =>
    intro c j res j' hj_j' hj'_n hd hres
    exfalso; omega
  | succ d' ih =>
    intro c j res j' hj_j' hj'_n hd hres
    by_cases heq : j.val = j'.val
    · -- j' = j: use first_cell
      have hjn : j.val < n.val := by omega
      obtain ⟨idx, sums_j, alpha_s, c_old, beta_c, newv,
              hidx_eq, hsj_eq, halpha_s_eq, hc_old_eq, hbeta_c_eq,
              hnewv_eq, hres_at_idx⟩ :=
        left_cupdate_jloop_first_cell n alpha beta sums c_row_start c j res hjn hres
      have hjj' : j = j' := usize_val_inj j j' heq
      refine ⟨idx, sums_j, alpha_s, c_old, beta_c, newv, ?_, ?_, halpha_s_eq,
              hc_old_eq, hbeta_c_eq, hnewv_eq, hres_at_idx⟩
      · rw [← hjj']; exact hidx_eq
      · rw [← hjj']; exact hsj_eq
    · -- j' > j: recurse via IH
      have hj_lt_j' : j.val < j'.val := by omega
      have hjn : j.val < n.val := by omega
      unfold symm_optimized.symm_loop0_loop2 at hres
      rw [loop_unfold] at hres
      simp only [] at hres
      cases hbody : symm_optimized.symm_loop0_loop2.body n alpha beta sums
                    c_row_start c j with
      | ok cf =>
        rw [hbody] at hres
        cases cf with
        | cont state =>
          obtain ⟨c1, j1⟩ := state
          simp only at hres
          have ⟨_, _, hj1⟩ := left_cupdate_jbody_cont_props n alpha beta sums
                                c_row_start c j c1 j1 hbody
          have hj1_j' : j1.val ≤ j'.val := by omega
          have hd' : n.val - j1.val ≤ d' := by omega
          obtain ⟨idx, sums_j, alpha_s, c1_old, beta_c, newv,
                  hidx_eq, hsj_eq, halpha_s_eq, hc1_old_eq, hbeta_c_eq,
                  hnewv_eq, hres_at_idx⟩ :=
            ih c1 j1 res j' hj1_j' hj'_n hd' hres
          -- Need to convert c1's value at idx back to c's value at idx
          -- The body modified c at index = c_row_start + j (which has value <  idx for j' > j)
          -- Specifically, idx = c_row_start + j' has idx.val ≥ c_row_start.val + j+1 > c_row_start.val + j
          obtain ⟨body_idx, _, _, _, _, _, _, hbody_idx_eq, _, _, _, _, _, _, _, hc1_set⟩ :=
            left_cupdate_jbody_cont_update_form n alpha beta sums c_row_start c j
              c1 j1 hbody
          -- Note: hc1_set : c1.val = c.val.set body_idx.val newv
          have hidx_val : idx.val = c_row_start.val + j'.val := by
            have hequiv := Std.UScalar.add_equiv c_row_start j'
            rw [hidx_eq] at hequiv
            omega
          have hbody_idx_val : body_idx.val = c_row_start.val + j.val := by
            have hequiv := Std.UScalar.add_equiv c_row_start j
            rw [hbody_idx_eq] at hequiv
            omega
          have hidx_ne_body_idx : body_idx.val ≠ idx.val := by omega
          -- Bridge c1[idx] = c[idx] via the set structure (idx ≠ body_idx)
          have hpres_cell : c1.val[idx.val]? = c.val[idx.val]? := by
            rw [hc1_set]
            rw [List.getElem?_set_neq]
            unfold Nat.not_eq; omega
          -- Now use hpres_cell to bridge: index_usize c1 idx = index_usize c idx
          have hidx_eq_slice : Slice.index_usize c idx = Slice.index_usize c1 idx := by
            simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hpres_cell]
          have hc_old_eq : Slice.index_usize c idx = ok c1_old := by
            rw [hidx_eq_slice]; exact hc1_old_eq
          refine ⟨idx, sums_j, alpha_s, c1_old, beta_c, newv, hidx_eq, hsj_eq,
                  halpha_s_eq, hc_old_eq, hbeta_c_eq, hnewv_eq, hres_at_idx⟩
        | done v =>
          simp only at hres
          unfold symm_optimized.symm_loop0_loop2.body at hbody
          rw [if_pos (show j < n from hjn)] at hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
          cases ok.inj hbody
      | fail e => rw [hbody] at hres; simp at hres
      | div => rw [hbody] at hres; simp at hres

/-- Clean wrapper for c-update each_cell. -/
theorem left_cupdate_jloop_each_cell_strong
  (n : Std.Usize) (alpha beta : Std.I32) (sums : alloc.vec.Vec Std.I32)
  (c_row_start : Std.Usize) (c : Slice Std.I32) (j : Std.Usize)
  (res : Slice Std.I32) (j' : Std.Usize)
  (hj_j' : j.val ≤ j'.val) (hj'_n : j'.val < n.val)
  (hres : symm_optimized.symm_loop0_loop2 n alpha beta c sums c_row_start j = ok res) :
  ∃ (idx : Std.Usize) (sums_j : Std.I32) (alpha_s : Std.I32)
    (c_old : Std.I32) (beta_c : Std.I32) (newv : Std.I32),
    c_row_start + j' = ok idx ∧
    alloc.vec.Vec.index_usize sums j' = ok sums_j ∧
    alpha * sums_j = ok alpha_s ∧
    Slice.index_usize c idx = ok c_old ∧
    beta * c_old = ok beta_c ∧
    alpha_s + beta_c = ok newv ∧
    res.val[idx.val]? = some newv :=
  left_cupdate_jloop_each_cell_strong_aux n alpha beta sums c_row_start
    (n.val - j.val) c j res j' hj_j' hj'_n (le_refl _) hres

/-- Characterizes the outer-i body's effect on cells in the i-th row.
    For each j' < n, the cell at `i*n + j'` in c1 equals the post-update value
    `alpha * sums1[j'] + beta * c[i*n + j']` (where sums1 is the body's output
    sums, i.e. the middle k-loop result). -/
theorem left_outer_ibody_irow_cell
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i : Std.Usize)
  (c1 : Slice Std.I32) (sums1 : alloc.vec.Vec Std.I32) (i1 : Std.Usize)
  (hsums_len : sums.length = n.val)
  (hbody : symm_optimized.symm_loop0.body m n alpha a b beta c sums i
            = ok (.cont (c1, sums1, i1)))
  (j' : Std.Usize) (hj'_n : j'.val < n.val) :
  ∃ (i_n : Std.Usize) (idx : Std.Usize) (sums1_j : Std.I32) (alpha_s : Std.I32)
    (c_old : Std.I32) (beta_c : Std.I32) (newv : Std.I32),
    i * n = ok i_n ∧
    i_n + j' = ok idx ∧
    alloc.vec.Vec.index_usize sums1 j' = ok sums1_j ∧
    alpha * sums1_j = ok alpha_s ∧
    Slice.index_usize c idx = ok c_old ∧
    beta * c_old = ok beta_c ∧
    alpha_s + beta_c = ok newv ∧
    c1.val[idx.val]? = some newv := by
  unfold symm_optimized.symm_loop0.body at hbody
  by_cases him : i.val < m.val
  · rw [if_pos (show i < m from him)] at hbody
    obtain ⟨sums_zero, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨sums_kloop, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨c_row_start, hcrs_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨c_cupd, hcupd_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    have hinj : (ControlFlow.cont (c_cupd, sums_kloop, _) : ControlFlow _ _)
                = ControlFlow.cont (c1, sums1, i1) := ok.inj hbody
    injection hinj with hpair
    have hsplit1 := Prod.mk.inj hpair
    have hc_eq : c_cupd = c1 := hsplit1.1
    have hrest := Prod.mk.inj hsplit1.2
    have hsums_eq : sums_kloop = sums1 := hrest.1
    -- Apply c-update each_cell_strong with c, sums_kloop, c_row_start, j=0
    obtain ⟨idx, sums_kloop_j, alpha_s, c_old, beta_c, newv,
            hidx_eq, hsk_eq, halpha_s_eq, hc_old_eq, hbeta_c_eq, hnewv_eq,
            hc_cupd_at_idx⟩ :=
      left_cupdate_jloop_each_cell_strong n alpha beta sums_kloop c_row_start
        c 0#usize c_cupd j' (Nat.zero_le _) hj'_n hcupd_eq
    refine ⟨c_row_start, idx, sums_kloop_j, alpha_s, c_old, beta_c, newv,
            hcrs_eq, hidx_eq, ?_, halpha_s_eq, hc_old_eq, hbeta_c_eq, hnewv_eq, ?_⟩
    · -- Vec.index_usize sums1 j' = ok sums_kloop_j (sums1 = sums_kloop)
      rw [← hsums_eq]; exact hsk_eq
    · -- c1.val[idx.val]? = some newv (c1 = c_cupd)
      rw [← hc_eq]; exact hc_cupd_at_idx
  · have him' : ¬ i < m := him
    rw [if_neg him'] at hbody
    have hinj := ok.inj hbody
    cases hinj

/-- CELL MATCH: for fixed i < m, j' < n, given the optimized outer body
    succeeds with (c1_opt, sums1, _) and the original j-loop (for the same i,
    starting at j=0) succeeds with (.Left, c1_orig), the cells at i*n + j' match. -/
theorem left_outer_cell_match
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (c : Slice Std.I32) (sums_init : alloc.vec.Vec Std.I32) (i : Std.Usize)
  (c1_opt : Slice Std.I32) (sums1 : alloc.vec.Vec Std.I32) (i1_opt : Std.Usize)
  (c1_orig : Slice Std.I32)
  (j' : Std.Usize)
  (hi_m : i.val < m.val)
  (hj'_n : j'.val < n.val)
  (hsums_len : sums_init.length = n.val)
  (hopt : symm_optimized.symm_loop0.body m n alpha a b beta c sums_init i
            = ok (.cont (c1_opt, sums1, i1_opt)))
  (horig_jloop : symm_original.symm_loop0_loop0 .Left m n alpha a b beta c m i 0#usize
                  = ok (.Left, c1_orig)) :
  c1_opt.val[(i.val * n.val + j'.val)]? = c1_orig.val[(i.val * n.val + j'.val)]? := by
  obtain ⟨i_n_opt, idx_opt, sums1_j_opt, alpha_s_opt, c_old_opt, beta_c_opt, newv_opt,
          hin_opt_eq, hidx_opt_eq, hsj_opt_eq, halpha_s_opt_eq, hc_old_opt_eq,
          hbeta_c_opt_eq, hnewv_opt_eq, hc1_opt_at⟩ :=
    left_outer_ibody_irow_cell m n alpha beta a b c sums_init i c1_opt sums1 i1_opt
      hsums_len hopt j' hj'_n
  have hi_n_opt_val : i_n_opt.val = i.val * n.val := by
    have hequiv := Std.UScalar.mul_equiv i n
    rw [show Std.UScalar.mul i n = i * n from rfl, hin_opt_eq] at hequiv
    omega
  have hidx_opt_val : idx_opt.val = i.val * n.val + j'.val := by
    have hequiv := Std.UScalar.add_equiv i_n_opt j'
    rw [hidx_opt_eq] at hequiv
    omega
  obtain ⟨sum_orig, i1_orig, index_orig, i2_orig, c_old_orig, i4_orig, i5_orig,
          hsum_orig_eq, hi1_orig_eq, hidx_orig_eq, hi2_orig_eq, hc_old_orig_eq,
          hi4_orig_eq, hi5_orig_eq, hres_orig_at⟩ :=
    original_left_jloop_each_cell_strong m n alpha beta a b m i c 0#usize
      (.Left, c1_orig) j' (Nat.zero_le _) hj'_n horig_jloop
  have hi1_orig_val : i1_orig.val = i.val * n.val := by
    have hequiv := Std.UScalar.mul_equiv i n
    rw [show Std.UScalar.mul i n = i * n from rfl, hi1_orig_eq] at hequiv
    omega
  have hindex_orig_val : index_orig.val = i.val * n.val + j'.val := by
    have hequiv := Std.UScalar.add_equiv i1_orig j'
    rw [hidx_orig_eq] at hequiv
    omega
  -- Extract middle k-loop call from hopt
  unfold symm_optimized.symm_loop0.body at hopt
  rw [if_pos (show i < m from hi_m)] at hopt
  obtain ⟨sums_zero, hzero_eq, hopt⟩ := do_eq_ok_extract _ _ _ hopt
  obtain ⟨a_row_start, har_eq, hopt⟩ := do_eq_ok_extract _ _ _ hopt
  obtain ⟨sums_kloop, hkloop_eq, hopt⟩ := do_eq_ok_extract _ _ _ hopt
  obtain ⟨_, _, hopt⟩ := do_eq_ok_extract _ _ _ hopt
  obtain ⟨_, _, hopt⟩ := do_eq_ok_extract _ _ _ hopt
  obtain ⟨_, _, hopt⟩ := do_eq_ok_extract _ _ _ hopt
  have hinj_opt : (ControlFlow.cont (_, sums_kloop, _) : ControlFlow _ _)
                  = ControlFlow.cont (c1_opt, sums1, i1_opt) := ok.inj hopt
  injection hinj_opt with hpair_opt
  have hsplit1_opt := Prod.mk.inj hpair_opt
  have hsplit2_opt := Prod.mk.inj hsplit1_opt.2
  have hsums_kloop_eq : sums_kloop = sums1 := hsplit2_opt.1
  have hsz_at_j' : sums_zero.val[j'.val]? = some 0#i32 :=
    left_zero_sums_makes_zero n sums_init sums_zero hsums_len hzero_eq j' hj'_n
  have hsums1_j'_eq_sum_orig : sums1.val[j'.val]? = some sum_orig := by
    rw [← hsums_kloop_eq]
    exact left_kloop_match m n a b a_row_start i j' sums_zero 0#usize 0#i32
      sums_kloop sum_orig har_eq hj'_n hsz_at_j' hkloop_eq hsum_orig_eq
  have hsj_opt_val : sums1.val[j'.val]? = some sums1_j_opt :=
    index_usize_eq_some _ _ _ hsj_opt_eq
  have hsj_eq_orig : sums1_j_opt = sum_orig := by
    have : some sums1_j_opt = some sum_orig := by
      rw [← hsj_opt_val]; exact hsums1_j'_eq_sum_orig
    exact Option.some.inj this
  have halpha_match : alpha_s_opt = i2_orig := by
    rw [hsj_eq_orig] at halpha_s_opt_eq
    rw [halpha_s_opt_eq] at hi2_orig_eq
    exact ok.inj hi2_orig_eq
  have hidx_same : idx_opt = index_orig := usize_val_inj _ _ (by omega)
  rw [hidx_same] at hc_old_opt_eq
  have hc_old_match : c_old_opt = c_old_orig := by
    rw [hc_old_opt_eq] at hc_old_orig_eq
    exact ok.inj hc_old_orig_eq
  have hbeta_match : beta_c_opt = i4_orig := by
    rw [hc_old_match] at hbeta_c_opt_eq
    rw [hbeta_c_opt_eq] at hi4_orig_eq
    exact ok.inj hi4_orig_eq
  have hnewv_match : newv_opt = i5_orig := by
    rw [halpha_match, hbeta_match] at hnewv_opt_eq
    rw [hnewv_opt_eq] at hi5_orig_eq
    exact ok.inj hi5_orig_eq
  rw [hidx_same] at hc1_opt_at
  rw [show (i.val * n.val + j'.val) = index_orig.val from hindex_orig_val.symm]
  rw [hc1_opt_at, hres_orig_at, hnewv_match]

/-- The outer-i body preserves cells of c outside the i-th row
    `[i*n, (i+1)*n)`. -/
theorem left_outer_ibody_preserves_outside_irow
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i : Std.Usize)
  (c1 : Slice Std.I32) (sums1 : alloc.vec.Vec Std.I32) (i1 : Std.Usize)
  (hsums_len : sums.length = n.val)
  (hbody : symm_optimized.symm_loop0.body m n alpha a b beta c sums i
            = ok (.cont (c1, sums1, i1)))
  (idx : Nat)
  (hidx_out : idx < i.val * n.val ∨ i.val * n.val + n.val ≤ idx) :
  c1.val[idx]? = c.val[idx]? := by
  unfold symm_optimized.symm_loop0.body at hbody
  by_cases him : i.val < m.val
  · rw [if_pos (show i < m from him)] at hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨c_row_start, hcrs_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨c_cupd, hcupd_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    have hinj : (ControlFlow.cont (c_cupd, _, _) : ControlFlow _ _)
                = ControlFlow.cont (c1, sums1, i1) := ok.inj hbody
    injection hinj with hpair
    have hc_eq : c_cupd = c1 := (Prod.mk.inj hpair).1
    -- Get c_row_start.val = i.val * n.val
    have hcrs_val : c_row_start.val = i.val * n.val := by
      have hequiv := Std.UScalar.mul_equiv i n
      rw [show Std.UScalar.mul i n = i * n from rfl, hcrs_eq] at hequiv
      omega
    have hidx_out' : idx < c_row_start.val ∨ c_row_start.val + n.val ≤ idx := by
      rcases hidx_out with h | h
      · left; omega
      · right; omega
    have hcupd_out := left_cupdate_jloop_preserves_outside_row n alpha beta _
                        c_row_start c 0#usize c_cupd hcupd_eq idx hidx_out'
    rw [← hc_eq]; exact hcupd_out
  · have him' : ¬ i < m := him
    rw [if_neg him'] at hbody
    have hinj := ok.inj hbody
    cases hinj

/-- Full row val equality after one outer iteration. Combines cell_match for
    cells in row i with preservation lemmas for cells outside the row. -/
theorem left_outer_ibody_val_match
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (c : Slice Std.I32) (sums_init : alloc.vec.Vec Std.I32) (i : Std.Usize)
  (c1_opt : Slice Std.I32) (sums1 : alloc.vec.Vec Std.I32) (i1_opt : Std.Usize)
  (c1_orig : Slice Std.I32) (i1_orig : Std.Usize)
  (hi_m : i.val < m.val)
  (hsums_len : sums_init.length = n.val)
  (hopt : symm_optimized.symm_loop0.body m n alpha a b beta c sums_init i
            = ok (.cont (c1_opt, sums1, i1_opt)))
  (horig : symm_original.symm_loop0.body m n alpha a b beta m .Left c i
            = ok (.cont (.Left, c1_orig, i1_orig))) :
  c1_opt.val = c1_orig.val := by
  have horig_jloop : symm_original.symm_loop0_loop0 .Left m n alpha a b beta c m i
                       0#usize = ok (.Left, c1_orig) := by
    unfold symm_original.symm_loop0.body at horig
    rw [if_pos (show i < m from hi_m)] at horig
    simp only at horig
    obtain ⟨pair, hjloop_eq, horig⟩ := do_eq_ok_extract _ _ _ horig
    obtain ⟨side2, c2⟩ := pair
    obtain ⟨_, _, horig⟩ := do_eq_ok_extract _ _ _ horig
    have hinj : (ControlFlow.cont (side2, c2, _) : ControlFlow _ _)
                = ControlFlow.cont (symm_original.OriginalSide.Left, c1_orig, i1_orig) :=
      ok.inj horig
    injection hinj with hpair
    have hsplit1 := Prod.mk.inj hpair
    have hsplit2 := Prod.mk.inj hsplit1.2
    have hside2_eq : side2 = .Left := hsplit1.1
    have hc2_eq : c2 = c1_orig := hsplit2.1
    rw [hjloop_eq, hside2_eq, hc2_eq]
  apply List.ext_getElem?
  intro idx
  by_cases hidx_row : i.val * n.val ≤ idx ∧ idx < i.val * n.val + n.val
  · obtain ⟨hge, hlt⟩ := hidx_row
    have hj'_n : idx - i.val * n.val < n.val := by omega
    have hj'_bound : idx - i.val * n.val < 2 ^ Std.UScalarTy.Usize.numBits := by
      have : n.val < 2 ^ Std.UScalarTy.Usize.numBits := n.bv.isLt
      omega
    let j' : Std.Usize := Std.UScalar.ofNatCore (idx - i.val * n.val) hj'_bound
    have hj'_val : j'.val = idx - i.val * n.val := by
      show (Std.UScalar.ofNatCore (idx - i.val * n.val) hj'_bound).bv.toNat
           = idx - i.val * n.val
      unfold Std.UScalar.ofNatCore
      simp
    have hj'_n' : j'.val < n.val := by rw [hj'_val]; exact hj'_n
    have hidx_eq : idx = i.val * n.val + j'.val := by rw [hj'_val]; omega
    rw [hidx_eq]
    exact left_outer_cell_match m n alpha beta a b c sums_init i
            c1_opt sums1 i1_opt c1_orig j' hi_m hj'_n' hsums_len hopt horig_jloop
  · push_neg at hidx_row
    have hidx_out : idx < i.val * n.val ∨ i.val * n.val + n.val ≤ idx := by
      by_cases h : idx < i.val * n.val
      · left; exact h
      · push_neg at h; right; exact hidx_row h
    have hopt_pres := left_outer_ibody_preserves_outside_irow m n alpha beta a b c
                        sums_init i c1_opt sums1 i1_opt hsums_len hopt idx hidx_out
    have horig_pres := original_left_outer_ibody_preserves_outside_irow m n alpha beta
                        a b m c i c1_orig i1_orig horig idx hidx_out
    rw [hopt_pres, horig_pres]

/-- The outer-i loop preserves cells of c at indices below `i_start*n`
    (cells in rows above the loop's starting row). Direct fuel induction,
    since this requires tracking `i ≥ i_start` through the recursion. -/
theorem left_outer_iloop_preserves_below_aux
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (i_start : Std.Usize) :
  ∀ (d : Nat) (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i : Std.Usize)
    (res : Slice Std.I32) (idx : Nat),
    sums.length = n.val →
    i_start.val ≤ i.val →
    idx < i_start.val * n.val →
    m.val - i.val ≤ d →
    symm_optimized.symm_loop0 m n alpha a b beta c sums i = ok res →
    res.val[idx]? = c.val[idx]? := by
  intro d
  induction d with
  | zero =>
    intro c sums i res idx hsums_len hi_start hidx hd hres
    have him : ¬ i.val < m.val := by omega
    have hterm := left_outer_iloop_terminal m n alpha beta a b c sums i him
    rw [hterm] at hres
    rw [← ok.inj hres]
  | succ d' ih =>
    intro c sums i res idx hsums_len hi_start hidx hd hres
    by_cases him : i.val < m.val
    · obtain ⟨c1, sums1, i1, hbody, hi1, hrec⟩ :=
        left_outer_iloop_one_step m n alpha beta a b c sums i res him hres
      -- Body preserves cells at idx < i*n (since idx < i_start*n ≤ i*n)
      have hidx_out : idx < i.val * n.val ∨ i.val * n.val + n.val ≤ idx := by
        left
        have hi_n_mono : i_start.val * n.val ≤ i.val * n.val :=
          Nat.mul_le_mul_right n.val hi_start
        omega
      have hbody_pres := left_outer_ibody_preserves_outside_irow m n alpha beta a b
                          c sums i c1 sums1 i1 hsums_len hbody idx hidx_out
      -- Need sums1.length = n.val and i1 ≥ i_start for IH
      have hsums1_len : sums1.length = n.val := by
        unfold symm_optimized.symm_loop0.body at hbody
        rw [if_pos (show i < m from him)] at hbody
        obtain ⟨sums_zero, hzero_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨sums_kloop, hkloop_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        have hinj : (ControlFlow.cont (_, sums_kloop, _) : ControlFlow _ _)
                    = ControlFlow.cont (c1, sums1, i1) := ok.inj hbody
        injection hinj with hpair
        have hsplit1 := Prod.mk.inj hpair
        have hsplit2 := Prod.mk.inj hsplit1.2
        have : sums_kloop = sums1 := hsplit2.1
        rw [← this]
        have h1 : sums_kloop.length = sums_zero.length :=
          left_middle_kloop_len_preserved m n a b _ sums_zero 0#usize
            sums_kloop hkloop_eq
        have h2 : sums_zero.length = sums.length :=
          left_zero_sums_len_preserved n sums 0#usize hsums_len
            (Nat.zero_le _) sums_zero hzero_eq
        rw [h1, h2, hsums_len]
      have hi1_ge : i_start.val ≤ i1.val := by omega
      have hd' : m.val - i1.val ≤ d' := by omega
      have hrec_res := ih c1 sums1 i1 res idx hsums1_len hi1_ge hidx hd' hrec
      rw [hrec_res, hbody_pres]
    · push_neg at him
      have hterm := left_outer_iloop_terminal m n alpha beta a b c sums i (by omega)
      rw [hterm] at hres
      rw [← ok.inj hres]

/-- Clean wrapper: outer-i loop preserves cells at indices below `i*n`. -/
theorem left_outer_iloop_preserves_below
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i : Std.Usize)
  (res : Slice Std.I32)
  (hsums_len : sums.length = n.val)
  (hres : symm_optimized.symm_loop0 m n alpha a b beta c sums i = ok res)
  (idx : Nat) (hidx : idx < i.val * n.val) :
  res.val[idx]? = c.val[idx]? :=
  left_outer_iloop_preserves_below_aux m n alpha beta a b i
    (m.val - i.val) c sums i res idx hsums_len (le_refl _) hidx (le_refl _) hres

/-- First-iteration row content for the outer-i loop: if the loop starts at
    i_start (with i_start < m) and succeeds, then for each j' < n the cell at
    `i_start*n + j'` in `res` holds the value computed by iteration i_start's
    c-update step. -/
theorem left_outer_iloop_first_irow
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i_start : Std.Usize)
  (res : Slice Std.I32)
  (hsums_len : sums.length = n.val)
  (hi_start_m : i_start.val < m.val)
  (hres : symm_optimized.symm_loop0 m n alpha a b beta c sums i_start = ok res)
  (j' : Std.Usize) (hj'_n : j'.val < n.val) :
  ∃ (i_n : Std.Usize) (idx : Std.Usize) (sums1_j : Std.I32) (alpha_s : Std.I32)
    (c_old : Std.I32) (beta_c : Std.I32) (newv : Std.I32)
    (sums1 : alloc.vec.Vec Std.I32),
    i_start * n = ok i_n ∧
    i_n + j' = ok idx ∧
    alloc.vec.Vec.index_usize sums1 j' = ok sums1_j ∧
    alpha * sums1_j = ok alpha_s ∧
    Slice.index_usize c idx = ok c_old ∧
    beta * c_old = ok beta_c ∧
    alpha_s + beta_c = ok newv ∧
    res.val[idx.val]? = some newv := by
  obtain ⟨c1, sums1, i1, hbody, hi1, hrec⟩ :=
    left_outer_iloop_one_step m n alpha beta a b c sums i_start res hi_start_m hres
  -- Body content at the first iteration for cell j'
  obtain ⟨i_n, idx, sums1_j, alpha_s, c_old, beta_c, newv,
          hin_eq, hidx_eq, hsj1_eq, halpha_s_eq, hc_old_eq, hbeta_c_eq, hnewv_eq,
          hc1_at_idx⟩ :=
    left_outer_ibody_irow_cell m n alpha beta a b c sums i_start c1 sums1 i1
      hsums_len hbody j' hj'_n
  -- The rest of the loop (from i1 = i_start + 1) preserves cells below i1*n
  -- idx = i_start * n + j' = i_n + j', which is < (i_start + 1) * n = i1 * n
  -- since j' < n
  have hin_val : i_n.val = i_start.val * n.val := by
    have hequiv := Std.UScalar.mul_equiv i_start n
    rw [show Std.UScalar.mul i_start n = i_start * n from rfl, hin_eq] at hequiv
    omega
  have hidx_val : idx.val = i_n.val + j'.val := by
    have hequiv := Std.UScalar.add_equiv i_n j'
    rw [hidx_eq] at hequiv
    omega
  have hidx_lt_i1_n : idx.val < i1.val * n.val := by
    have h1 : i1.val * n.val = (i_start.val + 1) * n.val := by
      rw [hi1]
    have h2 : (i_start.val + 1) * n.val = i_start.val * n.val + n.val := by ring
    omega
  -- Need sums1.length = n.val to invoke preserves_below
  have hsums1_len : sums1.length = n.val := by
    unfold symm_optimized.symm_loop0.body at hbody
    rw [if_pos (show i_start < m from hi_start_m)] at hbody
    obtain ⟨sums_zero, hzero_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨sums_kloop, hkloop_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
    have hinj : (ControlFlow.cont (_, sums_kloop, _) : ControlFlow _ _)
                = ControlFlow.cont (c1, sums1, i1) := ok.inj hbody
    injection hinj with hpair
    have hsplit1 := Prod.mk.inj hpair
    have hsplit2 := Prod.mk.inj hsplit1.2
    have : sums_kloop = sums1 := hsplit2.1
    rw [← this]
    have h1 : sums_kloop.length = sums_zero.length :=
      left_middle_kloop_len_preserved m n a b _ sums_zero 0#usize sums_kloop hkloop_eq
    have h2 : sums_zero.length = sums.length :=
      left_zero_sums_len_preserved n sums 0#usize hsums_len
        (Nat.zero_le _) sums_zero hzero_eq
    rw [h1, h2, hsums_len]
  have hres_pres := left_outer_iloop_preserves_below m n alpha beta a b c1 sums1 i1
                      res hsums1_len hrec idx.val hidx_lt_i1_n
  refine ⟨i_n, idx, sums1_j, alpha_s, c_old, beta_c, newv, sums1,
          hin_eq, hidx_eq, hsj1_eq, halpha_s_eq, hc_old_eq, hbeta_c_eq, hnewv_eq, ?_⟩
  rw [hres_pres]; exact hc1_at_idx

/-- For each `i` in `[i_start, m)` and each `j' < n`, the cell at `i*n + j'`
    in the loop's result holds the value computed by iteration `i`'s c-update
    step. Proven by induction on `m.val - i_start.val`, leveraging row preservation
    to convert intermediate c states back to the original. -/
theorem left_outer_iloop_each_irow_aux
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32) :
  ∀ (d : Nat) (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32)
    (i_start : Std.Usize) (res : Slice Std.I32) (i : Std.Usize) (j' : Std.Usize),
    sums.length = n.val →
    i_start.val ≤ i.val →
    i.val < m.val →
    j'.val < n.val →
    m.val - i_start.val ≤ d →
    symm_optimized.symm_loop0 m n alpha a b beta c sums i_start = ok res →
    ∃ (i_n : Std.Usize) (idx : Std.Usize) (sums1_j : Std.I32) (alpha_s : Std.I32)
      (c_old : Std.I32) (beta_c : Std.I32) (newv : Std.I32)
      (sums1 : alloc.vec.Vec Std.I32),
      i * n = ok i_n ∧
      i_n + j' = ok idx ∧
      alloc.vec.Vec.index_usize sums1 j' = ok sums1_j ∧
      alpha * sums1_j = ok alpha_s ∧
      Slice.index_usize c idx = ok c_old ∧
      beta * c_old = ok beta_c ∧
      alpha_s + beta_c = ok newv ∧
      res.val[idx.val]? = some newv := by
  intro d
  induction d with
  | zero =>
    intro c sums i_start res i j' _ hi_start_i hi_m _ hd _
    exfalso; omega
  | succ d' ih =>
    intro c sums i_start res i j' hsums_len hi_start_i hi_m hj'_n hd hres
    by_cases heq : i.val = i_start.val
    · -- i = i_start: use first_irow
      have hi_start_m : i_start.val < m.val := by omega
      obtain ⟨i_n, idx, sums1_j, alpha_s, c_old, beta_c, newv, sums1,
              hin_eq, hidx_eq, hsj1_eq, halpha_s_eq, hc_old_eq, hbeta_c_eq,
              hnewv_eq, hres_at_idx⟩ :=
        left_outer_iloop_first_irow m n alpha beta a b c sums i_start res
          hsums_len hi_start_m hres j' hj'_n
      have hii_start : i = i_start := usize_val_inj i i_start heq
      refine ⟨i_n, idx, sums1_j, alpha_s, c_old, beta_c, newv, sums1, ?_, hidx_eq,
              hsj1_eq, halpha_s_eq, hc_old_eq, hbeta_c_eq, hnewv_eq, hres_at_idx⟩
      rw [hii_start]; exact hin_eq
    · -- i > i_start: recurse via IH
      have hi_start_lt_i : i_start.val < i.val := by omega
      have hi_start_m : i_start.val < m.val := by omega
      obtain ⟨c1, sums1, i1, hbody, hi1, hrec⟩ :=
        left_outer_iloop_one_step m n alpha beta a b c sums i_start res
          hi_start_m hres
      -- Need sums1.length = n.val for the IH
      have hsums1_len : sums1.length = n.val := by
        unfold symm_optimized.symm_loop0.body at hbody
        rw [if_pos (show i_start < m from hi_start_m)] at hbody
        obtain ⟨sums_zero, hzero_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨sums_kloop, hkloop_eq, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        obtain ⟨_, _, hbody⟩ := do_eq_ok_extract _ _ _ hbody
        have hinj : (ControlFlow.cont (_, sums_kloop, _) : ControlFlow _ _)
                    = ControlFlow.cont (c1, sums1, i1) := ok.inj hbody
        injection hinj with hpair
        have hsplit1 := Prod.mk.inj hpair
        have hsplit2 := Prod.mk.inj hsplit1.2
        have : sums_kloop = sums1 := hsplit2.1
        rw [← this]
        have h1 : sums_kloop.length = sums_zero.length :=
          left_middle_kloop_len_preserved m n a b _ sums_zero 0#usize sums_kloop hkloop_eq
        have h2 : sums_zero.length = sums.length :=
          left_zero_sums_len_preserved n sums 0#usize hsums_len
            (Nat.zero_le _) sums_zero hzero_eq
        rw [h1, h2, hsums_len]
      have hi1_le_i : i1.val ≤ i.val := by omega
      have hd' : m.val - i1.val ≤ d' := by omega
      obtain ⟨i_n, idx, sums1_j', alpha_s, c1_old, beta_c, newv, sums_i,
              hin_eq, hidx_eq, hsj_eq, halpha_s_eq, hc1_old_eq, hbeta_c_eq,
              hnewv_eq, hres_at_idx⟩ :=
        ih c1 sums1 i1 res i j' hsums1_len hi1_le_i hi_m hj'_n hd' hrec
      -- Need to convert c1's value at idx back to c's value at idx
      -- idx = i*n + j' with i > i_start, so idx ≥ (i_start+1)*n. The body
      -- modified cells in [i_start*n, (i_start+1)*n). So idx is outside.
      have hidx_val : idx.val = i_n.val + j'.val := by
        have hequiv := Std.UScalar.add_equiv i_n j'
        rw [hidx_eq] at hequiv
        omega
      have hin_val : i_n.val = i.val * n.val := by
        have hequiv := Std.UScalar.mul_equiv i n
        rw [show Std.UScalar.mul i n = i * n from rfl, hin_eq] at hequiv
        omega
      have hidx_outside : idx.val < i_start.val * n.val ∨
                         i_start.val * n.val + n.val ≤ idx.val := by
        right
        have h1 : (i_start.val + 1) * n.val ≤ i.val * n.val :=
          Nat.mul_le_mul_right _ hi_start_lt_i
        have h2 : (i_start.val + 1) * n.val = i_start.val * n.val + n.val := by ring
        omega
      have hpres := left_outer_ibody_preserves_outside_irow m n alpha beta a b c sums
                      i_start c1 sums1 i1 hsums_len hbody idx.val hidx_outside
      -- hpres : c1.val[idx.val]? = c.val[idx.val]?
      -- Bridge index_usize c idx = index_usize c1 idx
      have hidx_eq_slice : Slice.index_usize c idx = Slice.index_usize c1 idx := by
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hpres]
      have hc_old_eq : Slice.index_usize c idx = ok c1_old := by
        rw [hidx_eq_slice]; exact hc1_old_eq
      refine ⟨i_n, idx, sums1_j', alpha_s, c1_old, beta_c, newv, sums_i,
              hin_eq, hidx_eq, hsj_eq, halpha_s_eq, hc_old_eq, hbeta_c_eq,
              hnewv_eq, hres_at_idx⟩

/-- Clean wrapper for outer-i loop each_irow. -/
theorem left_outer_iloop_each_irow
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i_start : Std.Usize)
  (res : Slice Std.I32) (i : Std.Usize) (j' : Std.Usize)
  (hsums_len : sums.length = n.val)
  (hi_start_i : i_start.val ≤ i.val)
  (hi_m : i.val < m.val)
  (hj'_n : j'.val < n.val)
  (hres : symm_optimized.symm_loop0 m n alpha a b beta c sums i_start = ok res) :
  ∃ (i_n : Std.Usize) (idx : Std.Usize) (sums1_j : Std.I32) (alpha_s : Std.I32)
    (c_old : Std.I32) (beta_c : Std.I32) (newv : Std.I32)
    (sums1 : alloc.vec.Vec Std.I32),
    i * n = ok i_n ∧
    i_n + j' = ok idx ∧
    alloc.vec.Vec.index_usize sums1 j' = ok sums1_j ∧
    alpha * sums1_j = ok alpha_s ∧
    Slice.index_usize c idx = ok c_old ∧
    beta * c_old = ok beta_c ∧
    alpha_s + beta_c = ok newv ∧
    res.val[idx.val]? = some newv :=
  left_outer_iloop_each_irow_aux m n alpha beta a b
    (m.val - i_start.val) c sums i_start res i j' hsums_len hi_start_i hi_m hj'_n
    (le_refl _) hres

/-- THE OUTER LOOP MATCH: under no-overflow assumption (implicit by both loops
    succeeding), the full optimized outer loop and original outer loop produce
    Slices with equal underlying lists. -/
theorem left_outer_iloop_match_aux
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32) :
  ∀ (d : Nat) (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32)
    (i_start : Std.Usize) (c_opt c_orig : Slice Std.I32),
    sums.length = n.val →
    m.val - i_start.val ≤ d →
    symm_optimized.symm_loop0 m n alpha a b beta c sums i_start = ok c_opt →
    symm_original.symm_loop0 .Left m n alpha a b beta c m i_start = ok c_orig →
    c_opt.val = c_orig.val := by
  intro d
  induction d with
  | zero =>
    intro c sums i_start c_opt c_orig hsums_len hd hopt horig
    have him : ¬ i_start.val < m.val := by omega
    have hterm_opt := left_outer_iloop_terminal m n alpha beta a b c sums i_start him
    have hterm_orig := original_left_outer_iloop_terminal m n alpha beta a b m c
                         i_start him
    rw [hterm_opt] at hopt
    rw [hterm_orig] at horig
    have : c = c_opt := ok.inj hopt
    have h2 : c = c_orig := ok.inj horig
    rw [← this, ← h2]
  | succ d' ih =>
    intro c sums i_start c_opt c_orig hsums_len hd hopt horig
    by_cases him : i_start.val < m.val
    · obtain ⟨c1_opt, sums1, i1_opt, hbody_opt, hi1_opt, hrec_opt⟩ :=
        left_outer_iloop_one_step m n alpha beta a b c sums i_start c_opt him hopt
      obtain ⟨c1_orig, i1_orig, hbody_orig, hi1_orig, hrec_orig⟩ :=
        original_left_outer_iloop_one_step m n alpha beta a b m c i_start c_orig him
          horig
      -- After one body iteration, c1_opt.val = c1_orig.val
      have hval_eq : c1_opt.val = c1_orig.val :=
        left_outer_ibody_val_match m n alpha beta a b c sums i_start c1_opt sums1
          i1_opt c1_orig i1_orig him hsums_len hbody_opt hbody_orig
      -- By slice_ext, c1_opt = c1_orig as Slices
      have hc1_eq : c1_opt = c1_orig := slice_ext c1_opt c1_orig hval_eq
      -- Similarly i1_opt = i1_orig
      have hi1_eq : i1_opt = i1_orig := usize_val_inj _ _ (by omega)
      -- Substitute in hrec_opt
      rw [hc1_eq, hi1_eq] at hrec_opt
      -- Need sums1.length = n.val for IH
      have hsums1_len : sums1.length = n.val := by
        unfold symm_optimized.symm_loop0.body at hbody_opt
        rw [if_pos (show i_start < m from him)] at hbody_opt
        obtain ⟨sums_zero, hzero_eq, hbody_opt⟩ := do_eq_ok_extract _ _ _ hbody_opt
        obtain ⟨_, _, hbody_opt⟩ := do_eq_ok_extract _ _ _ hbody_opt
        obtain ⟨sums_kloop, hkloop_eq, hbody_opt⟩ := do_eq_ok_extract _ _ _ hbody_opt
        obtain ⟨_, _, hbody_opt⟩ := do_eq_ok_extract _ _ _ hbody_opt
        obtain ⟨_, _, hbody_opt⟩ := do_eq_ok_extract _ _ _ hbody_opt
        obtain ⟨_, _, hbody_opt⟩ := do_eq_ok_extract _ _ _ hbody_opt
        have hinj : (ControlFlow.cont (_, sums_kloop, _) : ControlFlow _ _)
                    = ControlFlow.cont (c1_opt, sums1, i1_opt) := ok.inj hbody_opt
        injection hinj with hpair
        have hsplit1 := Prod.mk.inj hpair
        have hsplit2 := Prod.mk.inj hsplit1.2
        have hskloop_eq : sums_kloop = sums1 := hsplit2.1
        rw [← hskloop_eq]
        have h1 : sums_kloop.length = sums_zero.length :=
          left_middle_kloop_len_preserved m n a b _ sums_zero 0#usize sums_kloop hkloop_eq
        have h2 : sums_zero.length = sums.length :=
          left_zero_sums_len_preserved n sums 0#usize hsums_len
            (Nat.zero_le _) sums_zero hzero_eq
        rw [h1, h2, hsums_len]
      have hd' : m.val - i1_orig.val ≤ d' := by omega
      exact ih c1_orig sums1 i1_orig c_opt c_orig hsums1_len hd' hrec_opt hrec_orig
    · push_neg at him
      have hterm_opt := left_outer_iloop_terminal m n alpha beta a b c sums i_start
                         (by omega)
      have hterm_orig := original_left_outer_iloop_terminal m n alpha beta a b m c
                           i_start (by omega)
      rw [hterm_opt] at hopt
      rw [hterm_orig] at horig
      have : c = c_opt := ok.inj hopt
      have h2 : c = c_orig := ok.inj horig
      rw [← this, ← h2]

/-- Clean wrapper for the outer loop match. -/
theorem left_outer_iloop_match
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i_start : Std.Usize)
  (c_opt c_orig : Slice Std.I32)
  (hsums_len : sums.length = n.val)
  (hopt : symm_optimized.symm_loop0 m n alpha a b beta c sums i_start = ok c_opt)
  (horig : symm_original.symm_loop0 .Left m n alpha a b beta c m i_start = ok c_orig) :
  c_opt.val = c_orig.val :=
  left_outer_iloop_match_aux m n alpha beta a b
    (m.val - i_start.val) c sums i_start c_opt c_orig hsums_len (le_refl _) hopt horig

/-- The outer-i loop preserves cells of c at indices ≥ m*n (above the output
    matrix region). Uses invariant theorem with P(c') = c'.val[idx]? = c.val[idx]?. -/
theorem left_outer_iloop_preserves_above_mn
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i : Std.Usize)
  (res : Slice Std.I32)
  (hsums_len : sums.length = n.val)
  (hres : symm_optimized.symm_loop0 m n alpha a b beta c sums i = ok res)
  (idx : Nat) (hidx : m.val * n.val ≤ idx) :
  res.val[idx]? = c.val[idx]? :=
  left_outer_iloop_invariant m n alpha beta a b
    (fun c' => c'.val[idx]? = c.val[idx]?)
    c sums i res
    rfl
    hsums_len
    (fun c' sums' i' hsums'_len him' hP_c' c'' sums'' i'' hbody => by
      show c''.val[idx]? = c.val[idx]?
      -- The body at i' preserves cells outside [i'*n, i'*n + n).
      -- Need: idx ≥ i'*n + n. We have idx ≥ m*n ≥ (i'+1)*n = i'*n + n
      have hidx_out : idx < i'.val * n.val ∨ i'.val * n.val + n.val ≤ idx := by
        right
        have h1 : (i'.val + 1) * n.val ≤ m.val * n.val :=
          Nat.mul_le_mul_right _ him'
        have h2 : i'.val * n.val + n.val = (i'.val + 1) * n.val := by ring
        omega
      have hbody_out := left_outer_ibody_preserves_outside_irow m n alpha beta a b
                          c' sums' i' c'' sums'' i'' hsums'_len hbody idx hidx_out
      rw [hbody_out]; exact hP_c')
    hres

/-- Cells of c above c.length are vacuously preserved (both are none). This
    is a trivial fact but useful as a base case. -/
theorem left_outer_iloop_preserves_above_clength
  (m n : Std.Usize) (alpha beta : Std.I32) (a b : Slice Std.I32)
  (c : Slice Std.I32) (sums : alloc.vec.Vec Std.I32) (i : Std.Usize)
  (res : Slice Std.I32)
  (hsums_len : sums.length = n.val)
  (hres : symm_optimized.symm_loop0 m n alpha a b beta c sums i = ok res)
  (idx : Nat) (hidx : c.length ≤ idx) :
  res.val[idx]? = c.val[idx]? := by
  have hlen : res.length = c.length :=
    left_outer_iloop_len_preserved_via_inv m n alpha beta a b c sums i res
      hsums_len hres
  have h1 : res.val[idx]? = none := by
    rw [List.getElem?_eq_none_iff]
    show idx ≥ res.val.length
    have hrl : res.val.length = res.length := rfl
    rw [hrl, hlen]; exact hidx
  have h2 : c.val[idx]? = none := by
    rw [List.getElem?_eq_none_iff]
    have hcl : c.val.length = c.length := rfl
    rw [hcl]; exact hidx
  rw [h1, h2]

/-- The middle k-loop preserves cells above n.val (via invariant theorem). -/
theorem left_middle_kloop_preserves_above_n
  (m n : Std.Usize) (a b : Slice Std.I32) (a_row_start : Std.Usize)
  (sums : alloc.vec.Vec Std.I32) (k : Std.Usize) (res : alloc.vec.Vec Std.I32)
  (hres : symm_optimized.symm_loop0_loop1 m n a b sums a_row_start k = ok res)
  (idx : Nat) (hidx : n.val ≤ idx) :
  res.val[idx]? = sums.val[idx]? :=
  left_middle_kloop_invariant m n a b a_row_start
    (fun s => s.val[idx]? = sums.val[idx]?)
    sums k res
    rfl
    (fun s _ _ hP_s s' _ hbody => by
      show s'.val[idx]? = sums.val[idx]?
      rw [← hP_s]
      exact left_middle_kbody_preserves_above_n m n a b a_row_start s _ s' _
        hbody idx hidx)
    hres

/-- Each cell j' < n of the middle k-loop result is `some` (derived via the
    invariant theorem from length preservation). -/
theorem left_middle_kloop_cell_some_via_inv
  (m n : Std.Usize) (a b : Slice Std.I32) (a_row_start : Std.Usize)
  (sums : alloc.vec.Vec Std.I32) (k : Std.Usize) (res : alloc.vec.Vec Std.I32)
  (hsums_len : sums.length = n.val)
  (hres : symm_optimized.symm_loop0_loop1 m n a b sums a_row_start k = ok res)
  (j' : Std.Usize) (hj'_n : j'.val < n.val) :
  ∃ (v : Std.I32), res.val[j'.val]? = some v := by
  have hlen := left_middle_kloop_len_preserved_via_inv m n a b a_row_start sums k
                 res hres
  have hres_len : (↑res : List Std.I32).length = n.val := by
    show res.length = n.val; rw [hlen, hsums_len]
  cases hidx : (↑res : List Std.I32)[j'.val]? with
  | none =>
    exfalso
    rw [List.getElem?_eq_none_iff] at hidx
    omega
  | some v => exact ⟨v, rfl⟩

/-- TOP-LEVEL LEFT EQUIVALENCE (conditional): if both implementations succeed,
    the results are equal. Under the no-overflow assumption, this is the full
    Left-side equivalence. -/
theorem symm_left_equiv_when_succeed
  (m n : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) (beta : Std.I32) (c : Slice Std.I32)
  (c_opt c_orig : Slice Std.I32)
  (hopt : symm_optimized.symm .Left m n alpha a b beta c = ok c_opt)
  (horig : symm_original.symm .Left m n alpha a b beta c = ok c_orig) :
  c_opt = c_orig := by
  unfold symm_optimized.symm at hopt
  unfold symm_original.symm at horig
  simp only [bind_tc_ok] at hopt horig
  -- Both preambles: cases on m*m, m*n, dim checks, assert_sym.
  -- All these must succeed for the loops to be reached. We case-split and find
  -- the path through, eventually applying the outer loop match.
  cases hmul : (m : Std.Usize) * m with
  | ok rv =>
    rw [hmul] at hopt horig
    simp only [bind_tc_ok] at hopt horig
    cases hmul2 : (m : Std.Usize) * n with
    | ok rv2 =>
      rw [hmul2] at hopt horig
      simp only [bind_tc_ok] at hopt horig
      by_cases h1 : a.len = rv
      · simp only [h1, if_true] at hopt horig
        by_cases h2 : b.len = rv2
        · simp only [h2, if_true] at hopt horig
          by_cases h3 : c.len = rv2
          · simp only [h3, if_true] at hopt horig
            rw [assert_sym_equiv] at hopt
            cases hassert : symm_original.assert_sym a m with
            | ok _ =>
              rw [hassert] at hopt horig
              simp only [bind_tc_ok] at hopt horig
              cases hfe : alloc.vec.from_elem core.clone.CloneI32 0#i32 n with
              | ok sums =>
                rw [hfe] at hopt
                simp only [bind_tc_ok] at hopt
                have hsums_len : sums.length = n.val := by
                  have hspec := from_elem_i32_zero_spec n
                  rw [hfe] at hspec
                  rw [WP.spec_ok] at hspec
                  exact hspec.1
                have hval_eq := left_outer_iloop_match m n alpha beta a b c sums
                                 0#usize c_opt c_orig hsums_len hopt horig
                exact slice_ext c_opt c_orig hval_eq
              | fail e => rw [hfe] at hopt; simp at hopt
              | div => rw [hfe] at hopt; simp at hopt
            | fail e => rw [hassert] at horig; simp at horig
            | div => rw [hassert] at horig; simp at horig
          · simp only [h3, if_false] at hopt horig
            simp [core.fmt.Arguments.from_str] at hopt
        · simp only [h2, if_false] at hopt horig
          simp [core.fmt.Arguments.from_str] at hopt
      · simp only [h1, if_false] at hopt horig
        simp [core.fmt.Arguments.from_str] at hopt
    | fail e =>
      rw [hmul2] at hopt
      exfalso
      by_cases h1' : a.len = rv
      · rw [if_pos h1'] at hopt; cases hopt
      · rw [if_neg h1'] at hopt; cases hopt
    | div =>
      rw [hmul2] at hopt
      exfalso
      by_cases h1' : a.len = rv
      · rw [if_pos h1'] at hopt; cases hopt
      · rw [if_neg h1'] at hopt; cases hopt
  | fail e =>
    rw [hmul] at hopt
    cases hopt
  | div =>
    rw [hmul] at hopt
    cases hopt

end symm_equivalence

/-! ## ════════════════════════════════════════════════════════════════════
    ##                       MAIN RESULTS — TL;DR
    ## ════════════════════════════════════════════════════════════════════

    The two top-level equivalence theorems, restated here for easy reference.
    See the top of the file for the architecture overview.
-/

/-- **MAIN RESULT (Right side, unconditional).** The optimized and original
    Rust `symm` functions, when called with `side = Right`, are equal as
    `Result` values for all inputs (including failure cases). -/
theorem symm_equivalence_right_side
  (m n : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) (beta : Std.I32) (c : Slice Std.I32) :
  symm_optimized.symm symm_optimized.OptimizedSide.Right m n alpha a b beta c
  = symm_original.symm symm_original.OriginalSide.Right m n alpha a b beta c :=
  symm_equivalence.symm_right_equiv m n alpha a b beta c

/-- **MAIN RESULT (Left side, conditional on no overflow).** If both the
    optimized and original Rust `symm` functions succeed when called with
    `side = Left` and the same inputs, they produce equal `Slice` outputs.

    Under the no-overflow assumption (stated by the user), both implementations
    always succeed when given valid inputs, so this conditional equivalence
    constitutes a full equivalence in practice. The condition is necessary
    because the loop reordering in the optimized Left implementation can in
    principle cause failures at different points than the original under
    integer overflow. -/
theorem symm_equivalence_left_side
  (m n : Std.Usize) (alpha : Std.I32)
  (a b : Slice Std.I32) (beta : Std.I32) (c : Slice Std.I32)
  (c_opt c_orig : Slice Std.I32)
  (hopt : symm_optimized.symm symm_optimized.OptimizedSide.Left m n alpha a b beta c
            = ok c_opt)
  (horig : symm_original.symm symm_original.OriginalSide.Left m n alpha a b beta c
             = ok c_orig) :
  c_opt = c_orig :=
  symm_equivalence.symm_left_equiv_when_succeed m n alpha a b beta c c_opt c_orig
    hopt horig

/-! ════════════════════════════════════════════════════════════════════
    Axiom check (uncomment to verify):

    `#print axioms symm_equivalence_right_side`
    `#print axioms symm_equivalence_left_side`

    Both reduce to: `[propext, sorryAx, Classical.choice, Lean.ofReduceBool,
    Lean.trustCompiler, Quot.sound, Aeneas.Std.core.fmt.Formatter]`. The
    `sorryAx` comes from Aeneas's `core::fmt::Formatter` machinery used by
    the dimension-assert macros in the translated Rust — NOT from our proof.

    Verify our proof code is sorry-free with:
    `grep -cE "(^|[^a-zA-Z_])sorry([^a-zA-Z_]|$)|^axiom " Equivalence.lean`
    → `0`
    ════════════════════════════════════════════════════════════════════
-/
