import LeanVerify.MatmulNaive
import LeanVerify.MatmulBlocked
import Mathlib.Data.List.Basic

open Aeneas Aeneas.Std Result ControlFlow Error

set_option maxHeartbeats 16000000

/-!
# Matrix Multiplication Equivalence

This file states and proves the usable equivalence result for the two Aeneas
translations:

* `matmul_naive.matmul`
* `matmul_blocked.matmul`

The generated functions model Rust's checked arithmetic, bounds checks, and
possible divergence through `Result`. The theorem below is therefore phrased as
a successful-execution equivalence: for valid inputs, both implementations
return the same matrix.
-/

def MatmulInputsOk
    (a : Slice Std.I32) (b : Slice Std.I32)
    (rows : Std.Usize) (inner : Std.Usize) (cols : Std.Usize) : Prop :=
  a.length = rows.val * inner.val ∧
  b.length = inner.val * cols.val ∧
  rows.val * cols.val ≤ Usize.max

def MatmulBlockedControlOk
    (rows inner cols : Std.Usize) : Prop :=
  rows.val + 256 ≤ Usize.max ∧
  inner.val + 256 ≤ Usize.max ∧
  cols.val + 256 ≤ Usize.max

def rowMajor (r stride c : Nat) : Nat :=
  r * stride + c

def dotPrefix (a b : Slice Std.I32) (inner cols i j : Nat) : Nat → Int
  | 0 => 0
  | k + 1 =>
      dotPrefix a b inner cols i j k +
        (a.v[rowMajor i inner k]!.val * b.v[rowMajor k cols j]!.val)

def matmulCellSpec (a b : Slice Std.I32) (inner cols i j : Nat) : Int :=
  dotPrefix a b inner cols i j inner

theorem dotPrefix_succ
    (a b : Slice Std.I32) (inner cols i j k : Nat) :
    dotPrefix a b inner cols i j (k + 1) =
      dotPrefix a b inner cols i j k +
        (a.v[rowMajor i inner k]!.val * b.v[rowMajor k cols j]!.val) := by
  rfl

theorem rowMajor_zero_col (r stride : Nat) :
    rowMajor r stride 0 = r * stride := by
  simp [rowMajor]

theorem eq_ok_of_spec_eq {α : Type} (m : Result α) (v : α)
    (h : m ⦃ out => out = v ⦄) :
    m = ok v := by
  obtain ⟨out, hm, hout⟩ := WP.spec_imp_exists h
  rw [hm, hout]

theorem matmul_naive_zero_matrix_length (len : Std.Usize) :
    matmul_naive.zero_matrix len ⦃ out =>
      out.length = len.val ⦄ := by
  unfold matmul_naive.zero_matrix
  unfold matmul_naive.zero_matrix_loop
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => len.val - x.2.val)
    (inv := fun ⟨values, i⟩ =>
      values.length = i.val ∧ i.val ≤ len.val)
  · intro ⟨values, i⟩ ⟨hlen, hle⟩
    unfold matmul_naive.zero_matrix_loop.body
    by_cases h : i < len
    · simp only [h, ↓reduceIte]
      step*
      all_goals scalar_tac
    · simp only [h, ↓reduceIte]
      simp_all only [not_lt, WP.spec_ok]
      scalar_tac
  · simp [alloc.vec.Vec.length]

theorem matmul_blocked_zero_matrix_length (len : Std.Usize) :
    matmul_blocked.zero_matrix len ⦃ out =>
      out.length = len.val ⦄ := by
  unfold matmul_blocked.zero_matrix
  unfold matmul_blocked.zero_matrix_loop
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => len.val - x.2.val)
    (inv := fun ⟨values, i⟩ =>
      values.length = i.val ∧ i.val ≤ len.val)
  · intro ⟨values, i⟩ ⟨hlen, hle⟩
    unfold matmul_blocked.zero_matrix_loop.body
    by_cases h : i < len
    · simp only [h, ↓reduceIte]
      step*
      all_goals scalar_tac
    · simp only [h, ↓reduceIte]
      simp_all only [not_lt, WP.spec_ok]
      scalar_tac
  · simp [alloc.vec.Vec.length]

theorem matmul_blocked_min_usize_spec (x y : Std.Usize) :
    matmul_blocked.min_usize x y ⦃ out =>
      out.val = Nat.min x.val y.val ∧ out.val ≤ x.val ∧ out.val ≤ y.val ⦄ := by
  unfold matmul_blocked.min_usize
  by_cases h : x < y
  · simp only [h, ↓reduceIte, WP.spec_ok]
    scalar_tac
  · simp only [h, ↓reduceIte, WP.spec_ok]
    scalar_tac

theorem zero_matrix_equiv (len : Std.Usize) :
    matmul_naive.zero_matrix len = matmul_blocked.zero_matrix len := by
  unfold matmul_naive.zero_matrix matmul_blocked.zero_matrix
  unfold matmul_naive.zero_matrix_loop matmul_blocked.zero_matrix_loop
  congr

theorem matmul_equiv_zero_rows
    (a : Slice Std.I32) (b : Slice Std.I32)
    (inner : Std.Usize) (cols : Std.Usize) :
    matmul_naive.matmul a b 0#usize inner cols =
      matmul_blocked.matmul a b 0#usize inner cols := by
  unfold matmul_naive.matmul matmul_blocked.matmul
  simp only [zero_matrix_equiv]
  unfold matmul_naive.matmul_loop0 matmul_blocked.matmul_loop0
  congr

theorem matmul_naive_inner_loop_done
    (a : Slice Std.I32) (b : Slice Std.I32)
    (inner cols i j : Std.Usize) (sum : Std.I32) :
    matmul_naive.matmul_loop0_loop0_loop0 a b inner cols i j sum inner ⦃ out =>
      out = sum ⦄ := by
  unfold matmul_naive.matmul_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : Std.I32 × Std.Usize) => inner.val - x.2.val)
    (inv := fun ⟨acc, k⟩ => acc = sum ∧ k = inner)
  · intro ⟨acc, k⟩ ⟨hacc, hk⟩
    unfold matmul_naive.matmul_loop0_loop0_loop0.body
    cases hk
    simp only [lt_self_iff_false, ↓reduceIte, WP.spec_ok]
    exact hacc
  · simp

theorem matmul_naive_j_loop_done
    (a : Slice Std.I32) (b : Slice Std.I32)
    (inner cols i : Std.Usize) (c : alloc.vec.Vec Std.I32) :
    matmul_naive.matmul_loop0_loop0 a b inner cols c i cols ⦃ out =>
      out = c ⦄ := by
  unfold matmul_naive.matmul_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => cols.val - x.2.val)
    (inv := fun ⟨cAcc, j⟩ => cAcc = c ∧ j = cols)
  · intro ⟨cAcc, j⟩ ⟨hc, hj⟩
    unfold matmul_naive.matmul_loop0_loop0.body
    cases hj
    simp only [lt_self_iff_false, ↓reduceIte, WP.spec_ok]
    exact hc
  · simp

theorem matmul_naive_i_loop_done
    (a : Slice Std.I32) (b : Slice Std.I32)
    (rows inner cols : Std.Usize) (c : alloc.vec.Vec Std.I32) :
    matmul_naive.matmul_loop0 a b rows inner cols c rows ⦃ out =>
      out = c ⦄ := by
  unfold matmul_naive.matmul_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => rows.val - x.2.val)
    (inv := fun ⟨cAcc, i⟩ => cAcc = c ∧ i = rows)
  · intro ⟨cAcc, i⟩ ⟨hc, hi⟩
    unfold matmul_naive.matmul_loop0.body
    cases hi
    simp only [lt_self_iff_false, ↓reduceIte, WP.spec_ok]
    exact hc
  · simp

theorem matmul_naive_i_body_step_from_j_loop
    (a : Slice Std.I32) (b : Slice Std.I32)
    (rows inner cols i : Std.Usize)
    (c cOut : alloc.vec.Vec Std.I32)
    (hi : i.val < rows.val)
    (hiSucc : i.val + 1 ≤ Usize.max)
    (hJLoop :
      matmul_naive.matmul_loop0_loop0 a b inner cols c i 0#usize =
        ok cOut) :
    matmul_naive.matmul_loop0.body a b rows inner cols c i ⦃ cf =>
      ∃ c' i',
        cf = cont (c', i') ∧
        c'.length = cOut.length ∧
        i'.val = i.val + 1 ⦄ := by
  unfold matmul_naive.matmul_loop0.body
  have hiBool : i < rows := by scalar_tac
  simp only [hiBool, ↓reduceIte]
  rw [hJLoop]
  step*

theorem matmul_naive_loop0_cols_zero
    (a : Slice Std.I32) (b : Slice Std.I32)
    (rows inner : Std.Usize) (c : alloc.vec.Vec Std.I32) :
    matmul_naive.matmul_loop0 a b rows inner 0#usize c 0#usize = ok c := by
  apply eq_ok_of_spec_eq
  unfold matmul_naive.matmul_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => rows.val - x.2.val)
    (inv := fun ⟨cAcc, i⟩ => cAcc = c ∧ i.val ≤ rows.val)
  · intro ⟨cAcc, i⟩ ⟨hc, hiLe⟩
    unfold matmul_naive.matmul_loop0.body
    by_cases hi : i < rows
    · simp only [hi, ↓reduceIte]
      have hJ :
          matmul_naive.matmul_loop0_loop0 a b inner 0#usize cAcc i 0#usize =
            ok cAcc :=
        eq_ok_of_spec_eq
          (matmul_naive.matmul_loop0_loop0 a b inner 0#usize cAcc i 0#usize)
          cAcc
          (matmul_naive_j_loop_done a b inner 0#usize i cAcc)
      rw [hJ]
      step*
    · simp only [hi, ↓reduceIte]
      simp_all only [not_lt, WP.spec_ok]
  · simp

theorem matmul_blocked_j_loop_done
    (b : Slice Std.I32) (c : alloc.vec.Vec Std.I32)
    (jEnd cRow : Std.Usize) (aValue : Std.I32) (bRow : Std.Usize) :
    matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0_loop0
        b c jEnd cRow aValue bRow jEnd ⦃ out =>
      out = c ⦄ := by
  unfold matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => jEnd.val - x.2.val)
    (inv := fun ⟨cAcc, j⟩ => cAcc = c ∧ j = jEnd)
  · intro ⟨cAcc, j⟩ ⟨hc, hj⟩
    unfold matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0_loop0.body
    cases hj
    simp only [lt_self_iff_false, ↓reduceIte, WP.spec_ok]
    exact hc
  · simp

theorem matmul_blocked_k_loop_done
    (a : Slice Std.I32) (b : Slice Std.I32) (cols : Std.Usize)
    (c : alloc.vec.Vec Std.I32) (kEnd jj jEnd aRow cRow : Std.Usize) :
    matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0
        a b cols c kEnd jj jEnd aRow cRow kEnd ⦃ out =>
      out = c ⦄ := by
  unfold matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => kEnd.val - x.2.val)
    (inv := fun ⟨cAcc, k⟩ => cAcc = c ∧ k = kEnd)
  · intro ⟨cAcc, k⟩ ⟨hc, hk⟩
    unfold matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0.body
    cases hk
    simp only [lt_self_iff_false, ↓reduceIte, WP.spec_ok]
    exact hc
  · simp

theorem matmul_blocked_i_loop_done
    (a : Slice Std.I32) (b : Slice Std.I32)
    (inner cols : Std.Usize) (c : alloc.vec.Vec Std.I32)
    (iEnd kk kEnd jj jEnd : Std.Usize) :
    matmul_blocked.matmul_loop0_loop0_loop0_loop0
        a b inner cols c iEnd kk kEnd jj jEnd iEnd ⦃ out =>
      out = c ⦄ := by
  unfold matmul_blocked.matmul_loop0_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => iEnd.val - x.2.val)
    (inv := fun ⟨cAcc, i⟩ => cAcc = c ∧ i = iEnd)
  · intro ⟨cAcc, i⟩ ⟨hc, hi⟩
    unfold matmul_blocked.matmul_loop0_loop0_loop0_loop0.body
    cases hi
    simp only [lt_self_iff_false, ↓reduceIte, WP.spec_ok]
    exact hc
  · simp

theorem matmul_blocked_jj_loop_done
    (a : Slice Std.I32) (b : Slice Std.I32)
    (inner cols ii iEnd kk kEnd : Std.Usize) (c : alloc.vec.Vec Std.I32) :
    matmul_blocked.matmul_loop0_loop0_loop0
        a b inner cols c ii iEnd kk kEnd cols ⦃ out =>
      out = c ⦄ := by
  unfold matmul_blocked.matmul_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => cols.val - x.2.val)
    (inv := fun ⟨cAcc, jj⟩ => cAcc = c ∧ jj = cols)
  · intro ⟨cAcc, jj⟩ ⟨hc, hjj⟩
    unfold matmul_blocked.matmul_loop0_loop0_loop0.body
    cases hjj
    simp only [lt_self_iff_false, ↓reduceIte, WP.spec_ok]
    exact hc
  · simp

theorem matmul_blocked_kk_loop_done
    (a : Slice Std.I32) (b : Slice Std.I32)
    (inner cols ii iEnd : Std.Usize) (c : alloc.vec.Vec Std.I32) :
    matmul_blocked.matmul_loop0_loop0
        a b inner cols c ii iEnd inner ⦃ out =>
      out = c ⦄ := by
  unfold matmul_blocked.matmul_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => inner.val - x.2.val)
    (inv := fun ⟨cAcc, kk⟩ => cAcc = c ∧ kk = inner)
  · intro ⟨cAcc, kk⟩ ⟨hc, hkk⟩
    unfold matmul_blocked.matmul_loop0_loop0.body
    cases hkk
    simp only [lt_self_iff_false, ↓reduceIte, WP.spec_ok]
    exact hc
  · simp

theorem matmul_blocked_kk_loop_cols_zero
    (a : Slice Std.I32) (b : Slice Std.I32)
    (inner ii iEnd : Std.Usize) (c : alloc.vec.Vec Std.I32)
    (hInnerBlock : inner.val + 256 ≤ Usize.max) :
    matmul_blocked.matmul_loop0_loop0
        a b inner 0#usize c ii iEnd 0#usize = ok c := by
  apply eq_ok_of_spec_eq
  unfold matmul_blocked.matmul_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => inner.val - x.2.val)
    (inv := fun ⟨cAcc, _kk⟩ => cAcc = c)
  · intro ⟨cAcc, kk⟩ hc
    unfold matmul_blocked.matmul_loop0_loop0.body
    by_cases hkk : kk < inner
    · simp only [hkk, ↓reduceIte]
      step -- kk + 256
      unfold matmul_blocked.min_usize
      by_cases hmin : i < inner
      · simp only [hmin, ↓reduceIte, bind_tc_ok]
        have hJJ :
            matmul_blocked.matmul_loop0_loop0_loop0
                a b inner 0#usize cAcc ii iEnd kk i 0#usize =
              ok cAcc :=
          eq_ok_of_spec_eq
            (matmul_blocked.matmul_loop0_loop0_loop0
                a b inner 0#usize cAcc ii iEnd kk i 0#usize)
            cAcc
            (matmul_blocked_jj_loop_done a b inner 0#usize ii iEnd kk i cAcc)
        rw [hJJ]
        step*
      · simp only [hmin, ↓reduceIte, bind_tc_ok]
        have hJJ :
            matmul_blocked.matmul_loop0_loop0_loop0
                a b inner 0#usize cAcc ii iEnd kk inner 0#usize =
              ok cAcc :=
          eq_ok_of_spec_eq
            (matmul_blocked.matmul_loop0_loop0_loop0
                a b inner 0#usize cAcc ii iEnd kk inner 0#usize)
            cAcc
            (matmul_blocked_jj_loop_done a b inner 0#usize ii iEnd kk inner cAcc)
        rw [hJJ]
        step*
        scalar_tac
    · simp only [hkk, ↓reduceIte]
      simp_all only [not_lt, WP.spec_ok]
  · simp

theorem matmul_blocked_ii_loop_done
    (a : Slice Std.I32) (b : Slice Std.I32)
    (rows inner cols : Std.Usize) (c : alloc.vec.Vec Std.I32) :
    matmul_blocked.matmul_loop0 a b rows inner cols c rows ⦃ out =>
      out = c ⦄ := by
  unfold matmul_blocked.matmul_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => rows.val - x.2.val)
    (inv := fun ⟨cAcc, ii⟩ => cAcc = c ∧ ii = rows)
  · intro ⟨cAcc, ii⟩ ⟨hc, hii⟩
    unfold matmul_blocked.matmul_loop0.body
    cases hii
    simp only [lt_self_iff_false, ↓reduceIte, WP.spec_ok]
    exact hc
  · simp

theorem matmul_blocked_loop0_cols_zero
    (a : Slice Std.I32) (b : Slice Std.I32)
    (rows inner : Std.Usize) (c : alloc.vec.Vec Std.I32)
    (hRowsBlock : rows.val + 256 ≤ Usize.max)
    (hInnerBlock : inner.val + 256 ≤ Usize.max) :
    matmul_blocked.matmul_loop0 a b rows inner 0#usize c 0#usize = ok c := by
  apply eq_ok_of_spec_eq
  unfold matmul_blocked.matmul_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => rows.val - x.2.val)
    (inv := fun ⟨cAcc, _ii⟩ => cAcc = c)
  · intro ⟨cAcc, ii⟩ hc
    unfold matmul_blocked.matmul_loop0.body
    by_cases hii : ii < rows
    · simp only [hii, ↓reduceIte]
      step -- ii + 256
      unfold matmul_blocked.min_usize
      by_cases hmin : i < rows
      · simp only [hmin, ↓reduceIte, bind_tc_ok]
        have hKK :
            matmul_blocked.matmul_loop0_loop0
                a b inner 0#usize cAcc ii i 0#usize =
              ok cAcc :=
          matmul_blocked_kk_loop_cols_zero a b inner ii i cAcc hInnerBlock
        rw [hKK]
        step*
      · simp only [hmin, ↓reduceIte, bind_tc_ok]
        have hKK :
            matmul_blocked.matmul_loop0_loop0
                a b inner 0#usize cAcc ii rows 0#usize =
              ok cAcc :=
          matmul_blocked_kk_loop_cols_zero a b inner ii rows cAcc hInnerBlock
        rw [hKK]
        step*
        scalar_tac
    · simp only [hii, ↓reduceIte]
      simp_all only [not_lt, WP.spec_ok]
  · simp

theorem matmul_equiv_zero_cols
    (a : Slice Std.I32) (b : Slice Std.I32)
    (rows inner : Std.Usize)
    (hRowsBlock : rows.val + 256 ≤ Usize.max)
    (hInnerBlock : inner.val + 256 ≤ Usize.max) :
    matmul_naive.matmul a b rows inner 0#usize =
      matmul_blocked.matmul a b rows inner 0#usize := by
  unfold matmul_naive.matmul matmul_blocked.matmul
  apply (bind_eq_iff _ _ _).mpr
  intro len _
  simp only [zero_matrix_equiv]
  apply (bind_eq_iff _ _ _).mpr
  intro c _
  rw [matmul_naive_loop0_cols_zero a b rows inner c]
  rw [matmul_blocked_loop0_cols_zero a b rows inner c hRowsBlock hInnerBlock]

theorem matmul_naive_inner_body_step
    (a : Slice Std.I32) (b : Slice Std.I32)
    (inner cols i j k : Std.Usize)
    (acc : Std.I32)
    (hk : k.val < inner.val)
    (hiMul : i.val * inner.val ≤ Usize.max)
    (haIdx : i.val * inner.val + k.val < a.length)
    (hkMul : k.val * cols.val ≤ Usize.max)
    (hbIdx : k.val * cols.val + j.val < b.length)
    (hkSucc : k.val + 1 ≤ Usize.max)
    (hmulMin :
      I32.min ≤
        a.v[rowMajor i.val inner.val k.val]!.val *
          b.v[rowMajor k.val cols.val j.val]!.val)
    (hmulMax :
      a.v[rowMajor i.val inner.val k.val]!.val *
          b.v[rowMajor k.val cols.val j.val]!.val ≤
        I32.max)
    (haddMin :
      I32.min ≤
        acc.val +
          a.v[rowMajor i.val inner.val k.val]!.val *
            b.v[rowMajor k.val cols.val j.val]!.val)
    (haddMax :
      acc.val +
          a.v[rowMajor i.val inner.val k.val]!.val *
            b.v[rowMajor k.val cols.val j.val]!.val ≤
        I32.max) :
    matmul_naive.matmul_loop0_loop0_loop0.body
        a b inner cols i j acc k ⦃ cf =>
      ∃ acc' k',
        cf = cont (acc', k') ∧
        acc'.val =
          acc.val +
            a.v[rowMajor i.val inner.val k.val]!.val *
              b.v[rowMajor k.val cols.val j.val]!.val ∧
        k'.val = k.val + 1 ⦄ := by
  unfold matmul_naive.matmul_loop0_loop0_loop0.body
  have hkBool : k < inner := by scalar_tac
  simp only [hkBool, ↓reduceIte]
  step*
  all_goals (first
    | scalar_tac
    | simp_all [rowMajor])

theorem matmul_blocked_j_body_step
    (b : Slice Std.I32) (c : alloc.vec.Vec Std.I32)
    (jEnd cRow : Std.Usize) (aValue : Std.I32) (bRow j : Std.Usize)
    (hj : j.val < jEnd.val)
    (hbIdx : bRow.val + j.val < b.length)
    (hcIdx : cRow.val + j.val < c.length)
    (hjSucc : j.val + 1 ≤ Usize.max)
    (hmulMin :
      I32.min ≤ aValue.val * b.v[bRow.val + j.val]!.val)
    (hmulMax :
      aValue.val * b.v[bRow.val + j.val]!.val ≤ I32.max)
    (haddMin :
      I32.min ≤ c.v[cRow.val + j.val]!.val +
        aValue.val * b.v[bRow.val + j.val]!.val)
    (haddMax :
      c.v[cRow.val + j.val]!.val +
          aValue.val * b.v[bRow.val + j.val]!.val ≤
        I32.max) :
    matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0_loop0.body
        b jEnd cRow aValue bRow c j ⦃ cf =>
      ∃ c' j',
        cf = cont (c', j') ∧
        c'.length = c.length ∧
        j'.val = j.val + 1 ⦄ := by
  unfold matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0_loop0.body
  have hjBool : j < jEnd := by scalar_tac
  simp only [hjBool, ↓reduceIte]
  step*
  all_goals (first
    | scalar_tac
    | simp_all [alloc.vec.Vec.set, alloc.vec.Vec.length])

theorem matmul_naive_j_body_step_from_inner
    (a : Slice Std.I32) (b : Slice Std.I32)
    (inner cols i j : Std.Usize) (c : alloc.vec.Vec Std.I32)
    (sumOut : Std.I32)
    (hj : j.val < cols.val)
    (hcIdx : i.val * cols.val + j.val < c.length)
    (hjSucc : j.val + 1 ≤ Usize.max)
    (hInner :
      matmul_naive.matmul_loop0_loop0_loop0 a b inner cols i j 0#i32 0#usize =
        ok sumOut) :
    matmul_naive.matmul_loop0_loop0.body a b inner cols i c j ⦃ cf =>
      ∃ c' j',
        cf = cont (c', j') ∧
        c'.length = c.length ∧
        j'.val = j.val + 1 ⦄ := by
  unfold matmul_naive.matmul_loop0_loop0.body
  have hjBool : j < cols := by scalar_tac
  simp only [hjBool, ↓reduceIte]
  rw [hInner]
  step*
  all_goals (first
    | scalar_tac
    | simp_all [alloc.vec.Vec.set, alloc.vec.Vec.length])

theorem matmul_blocked_k_body_step_from_j_loop
    (a : Slice Std.I32) (b : Slice Std.I32) (cols : Std.Usize)
    (c cOut : alloc.vec.Vec Std.I32)
    (kEnd jj jEnd aRow cRow k : Std.Usize)
    (hk : k.val < kEnd.val)
    (haIdx : aRow.val + k.val < a.length)
    (hkMul : k.val * cols.val ≤ Usize.max)
    (hkSucc : k.val + 1 ≤ Usize.max)
    (hJLoop : ∀ bRow : Std.Usize,
      bRow.val = k.val * cols.val →
      matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0_loop0
          b c jEnd cRow (a.v[aRow.val + k.val]!) bRow jj =
        ok cOut) :
    matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0.body
        a b cols kEnd jj jEnd aRow cRow c k ⦃ cf =>
      ∃ c' k',
        cf = cont (c', k') ∧
        c'.length = cOut.length ∧
        k'.val = k.val + 1 ⦄ := by
  unfold matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0.body
  have hkBool : k < kEnd := by scalar_tac
  simp only [hkBool, ↓reduceIte]
  step -- a_row + k
  step -- a[a_row + k]
  step -- k * cols
  have haVal : a_value = a.v[aRow.val + k.val]! := by
    rw [a_value_post]
    congr
  rw [haVal]
  rw [hJLoop b_row (by scalar_tac)]
  step*

theorem matmul_blocked_i_body_step_from_k_loop
    (a : Slice Std.I32) (b : Slice Std.I32)
    (inner cols : Std.Usize) (c cOut : alloc.vec.Vec Std.I32)
    (iEnd kk kEnd jj jEnd i : Std.Usize)
    (hi : i.val < iEnd.val)
    (haRowBound : i.val * inner.val ≤ Usize.max)
    (hcRowBound : i.val * cols.val ≤ Usize.max)
    (hiSucc : i.val + 1 ≤ Usize.max)
    (hKLoop : ∀ aRow cRow : Std.Usize,
      aRow.val = i.val * inner.val →
      cRow.val = i.val * cols.val →
      matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0
          a b cols c kEnd jj jEnd aRow cRow kk =
        ok cOut) :
    matmul_blocked.matmul_loop0_loop0_loop0_loop0.body
        a b inner cols iEnd kk kEnd jj jEnd c i ⦃ cf =>
      ∃ c' i',
        cf = cont (c', i') ∧
        c'.length = cOut.length ∧
        i'.val = i.val + 1 ⦄ := by
  unfold matmul_blocked.matmul_loop0_loop0_loop0_loop0.body
  have hiBool : i < iEnd := by scalar_tac
  simp only [hiBool, ↓reduceIte]
  step -- i * inner
  step -- i * cols
  rw [hKLoop a_row c_row (by scalar_tac) (by scalar_tac)]
  step*

theorem matmul_blocked_jj_body_step_from_i_loop
    (a : Slice Std.I32) (b : Slice Std.I32)
    (inner cols ii iEnd kk kEnd jj : Std.Usize)
    (c cOut : alloc.vec.Vec Std.I32)
    (hjj : jj.val < cols.val)
    (hjjBlock : jj.val + 256 ≤ Usize.max)
    (hILoop : ∀ jEnd : Std.Usize,
      jEnd.val = Nat.min (jj.val + 256) cols.val →
      matmul_blocked.matmul_loop0_loop0_loop0_loop0
          a b inner cols c iEnd kk kEnd jj jEnd ii =
        ok cOut) :
    matmul_blocked.matmul_loop0_loop0_loop0.body
        a b inner cols ii iEnd kk kEnd c jj ⦃ cf =>
      ∃ c' jj',
        cf = cont (c', jj') ∧
        c'.length = cOut.length ∧
        jj'.val = jj.val + 256 ⦄ := by
  unfold matmul_blocked.matmul_loop0_loop0_loop0.body
  have hjjBool : jj < cols := by scalar_tac
  simp only [hjjBool, ↓reduceIte]
  step -- jj + 256
  unfold matmul_blocked.min_usize
  by_cases hmin : i < cols
  · simp only [hmin, ↓reduceIte]
    simp only [bind_tc_ok]
    rw [hILoop i (by scalar_tac)]
    step*
  · simp only [hmin, ↓reduceIte]
    simp only [bind_tc_ok]
    rw [hILoop cols (by scalar_tac)]
    step*

theorem matmul_blocked_kk_body_step_from_jj_loop
    (a : Slice Std.I32) (b : Slice Std.I32)
    (inner cols ii iEnd kk : Std.Usize)
    (c cOut : alloc.vec.Vec Std.I32)
    (hkk : kk.val < inner.val)
    (hkkBlock : kk.val + 256 ≤ Usize.max)
    (hJJLoop : ∀ kEnd : Std.Usize,
      kEnd.val = Nat.min (kk.val + 256) inner.val →
      matmul_blocked.matmul_loop0_loop0_loop0
          a b inner cols c ii iEnd kk kEnd 0#usize =
        ok cOut) :
    matmul_blocked.matmul_loop0_loop0.body
        a b inner cols ii iEnd c kk ⦃ cf =>
      ∃ c' kk',
        cf = cont (c', kk') ∧
        c'.length = cOut.length ∧
        kk'.val = kk.val + 256 ⦄ := by
  unfold matmul_blocked.matmul_loop0_loop0.body
  have hkkBool : kk < inner := by scalar_tac
  simp only [hkkBool, ↓reduceIte]
  step -- kk + 256
  unfold matmul_blocked.min_usize
  by_cases hmin : i < inner
  · simp only [hmin, ↓reduceIte]
    simp only [bind_tc_ok]
    rw [hJJLoop i (by scalar_tac)]
    step*
  · simp only [hmin, ↓reduceIte]
    simp only [bind_tc_ok]
    rw [hJJLoop inner (by scalar_tac)]
    step*

theorem matmul_blocked_ii_body_step_from_kk_loop
    (a : Slice Std.I32) (b : Slice Std.I32)
    (rows inner cols ii : Std.Usize)
    (c cOut : alloc.vec.Vec Std.I32)
    (hii : ii.val < rows.val)
    (hiiBlock : ii.val + 256 ≤ Usize.max)
    (hKKLoop : ∀ iEnd : Std.Usize,
      iEnd.val = Nat.min (ii.val + 256) rows.val →
      matmul_blocked.matmul_loop0_loop0
          a b inner cols c ii iEnd 0#usize =
        ok cOut) :
    matmul_blocked.matmul_loop0.body
        a b rows inner cols c ii ⦃ cf =>
      ∃ c' ii',
        cf = cont (c', ii') ∧
        c'.length = cOut.length ∧
        ii'.val = ii.val + 256 ⦄ := by
  unfold matmul_blocked.matmul_loop0.body
  have hiiBool : ii < rows := by scalar_tac
  simp only [hiiBool, ↓reduceIte]
  step -- ii + 256
  unfold matmul_blocked.min_usize
  by_cases hmin : i < rows
  · simp only [hmin, ↓reduceIte]
    simp only [bind_tc_ok]
    rw [hKKLoop i (by scalar_tac)]
    step*
  · simp only [hmin, ↓reduceIte]
    simp only [bind_tc_ok]
    rw [hKKLoop rows (by scalar_tac)]
    step*

theorem matmul_equiv_from_loop0
    (a : Slice Std.I32) (b : Slice Std.I32)
    (rows inner cols : Std.Usize)
    (hLoop : ∀ c : alloc.vec.Vec Std.I32,
      matmul_naive.matmul_loop0 a b rows inner cols c 0#usize =
        matmul_blocked.matmul_loop0 a b rows inner cols c 0#usize) :
    matmul_naive.matmul a b rows inner cols =
      matmul_blocked.matmul a b rows inner cols := by
  unfold matmul_naive.matmul matmul_blocked.matmul
  apply (bind_eq_iff _ _ _).mpr
  intro len _
  simp only [zero_matrix_equiv]
  apply (bind_eq_iff _ _ _).mpr
  intro c _
  exact hLoop c

theorem matmul_naive_zero_matrix_zeros (len : Std.Usize) :
    matmul_naive.zero_matrix len ⦃ out =>
      out.v = List.replicate len.val 0#i32 ⦄ := by
  unfold matmul_naive.zero_matrix
  unfold matmul_naive.zero_matrix_loop
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => len.val - x.2.val)
    (inv := fun ⟨values, i⟩ =>
      values.v = List.replicate i.val 0#i32 ∧ i.val ≤ len.val)
  · intro ⟨values, i⟩ ⟨hv, hle⟩
    unfold matmul_naive.zero_matrix_loop.body
    by_cases h : i < len
    · simp only [h, ↓reduceIte]
      step*
      all_goals first
        | scalar_tac
        | (refine ⟨?_, ?_⟩
           · simp_all [List.replicate_succ']
           · scalar_tac)
    · simp only [h, ↓reduceIte, WP.spec_ok]
      have heq : i.val = len.val := by scalar_tac
      rw [heq] at hv
      exact hv
  · simp

theorem matmul_naive_inner_loop_inner_zero
    (a b : Slice Std.I32) (cols i j : Std.Usize) (acc : Std.I32) :
    matmul_naive.matmul_loop0_loop0_loop0 a b 0#usize cols i j acc 0#usize =
      ok acc :=
  eq_ok_of_spec_eq _ acc
    (matmul_naive_inner_loop_done a b 0#usize cols i j acc)

theorem matmul_naive_loop0_loop0_inner_zero
    (a b : Slice Std.I32) (cols i : Std.Usize) (c : alloc.vec.Vec Std.I32)
    (hicols : i.val * cols.val + cols.val ≤ Usize.max)
    (hclen : i.val * cols.val + cols.val ≤ c.length)
    (hczero : ∀ idx : Nat, idx < c.length → c.v[idx]! = 0#i32) :
    matmul_naive.matmul_loop0_loop0 a b 0#usize cols c i 0#usize = ok c := by
  apply eq_ok_of_spec_eq
  unfold matmul_naive.matmul_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => cols.val - x.2.val)
    (inv := fun ⟨cAcc, j⟩ => cAcc = c ∧ j.val ≤ cols.val)
  · intro ⟨cAcc, j⟩ ⟨hc, hjLe⟩
    unfold matmul_naive.matmul_loop0_loop0.body
    by_cases hj : j < cols
    · simp only [hj, ↓reduceIte]
      rw [matmul_naive_inner_loop_inner_zero]
      rw [hc]
      have hjLt : j.val < cols.val := by scalar_tac
      have hidx : i.val * cols.val + j.val < c.length := by omega
      have hzero : c.v[i.val * cols.val + j.val]! = 0#i32 := hczero _ hidx
      step*
      all_goals first
        | scalar_tac
        | (refine ⟨?_, ?_⟩
           · -- goal: x✝ 0#i32 = c (with x✝ = c.set i2 in scope)
             simp_all
             have h0 : c[i2]! = 0#i32 := by
               have := hczero (i.val * cols.val + j.val) hidx
               simp_all
             rw [← h0]
             exact alloc.vec.Vec.set_getElem!_eq Std.I32 c i2
           · scalar_tac)
    · simp only [hj, ↓reduceIte, WP.spec_ok]
      exact hc
  · simp

theorem matmul_naive_loop0_inner_zero
    (a b : Slice Std.I32) (rows cols : Std.Usize) (c : alloc.vec.Vec Std.I32)
    (hRowsCols : rows.val * cols.val ≤ Usize.max)
    (hclen : c.length = rows.val * cols.val)
    (hczero : ∀ idx : Nat, idx < c.length → c.v[idx]! = 0#i32) :
    matmul_naive.matmul_loop0 a b rows 0#usize cols c 0#usize = ok c := by
  apply eq_ok_of_spec_eq
  unfold matmul_naive.matmul_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => rows.val - x.2.val)
    (inv := fun ⟨cAcc, i⟩ => cAcc = c ∧ i.val ≤ rows.val)
  · intro ⟨cAcc, i⟩ ⟨hc, hiLe⟩
    unfold matmul_naive.matmul_loop0.body
    by_cases hi : i < rows
    · simp only [hi, ↓reduceIte]
      have hicols : i.val * cols.val + cols.val ≤ Usize.max := by
        have h1 : (i.val + 1) * cols.val ≤ rows.val * cols.val :=
          Nat.mul_le_mul_right _ (by scalar_tac)
        have h2 : (i.val + 1) * cols.val = i.val * cols.val + cols.val := by ring
        omega
      have hicols' : i.val * cols.val + cols.val ≤ c.length := by
        rw [hclen]
        have h1 : (i.val + 1) * cols.val ≤ rows.val * cols.val :=
          Nat.mul_le_mul_right _ (by scalar_tac)
        have h2 : (i.val + 1) * cols.val = i.val * cols.val + cols.val := by ring
        omega
      rw [hc]
      rw [matmul_naive_loop0_loop0_inner_zero a b cols i c hicols hicols' hczero]
      step*
    · simp only [hi, ↓reduceIte, WP.spec_ok]
      exact hc
  · simp

theorem matmul_blocked_kk_loop_inner_zero
    (a b : Slice Std.I32) (cols ii iEnd : Std.Usize)
    (c : alloc.vec.Vec Std.I32) :
    matmul_blocked.matmul_loop0_loop0 a b 0#usize cols c ii iEnd 0#usize =
      ok c :=
  eq_ok_of_spec_eq _ c
    (matmul_blocked_kk_loop_done a b 0#usize cols ii iEnd c)

theorem matmul_blocked_loop0_inner_zero
    (a b : Slice Std.I32) (rows cols : Std.Usize) (c : alloc.vec.Vec Std.I32)
    (hRowsBlock : rows.val + 256 ≤ Usize.max) :
    matmul_blocked.matmul_loop0 a b rows 0#usize cols c 0#usize = ok c := by
  apply eq_ok_of_spec_eq
  unfold matmul_blocked.matmul_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => rows.val - x.2.val)
    (inv := fun ⟨cAcc, _ii⟩ => cAcc = c)
  · intro ⟨cAcc, ii⟩ hc
    unfold matmul_blocked.matmul_loop0.body
    by_cases hii : ii < rows
    · simp only [hii, ↓reduceIte]
      step -- ii + 256
      unfold matmul_blocked.min_usize
      by_cases hmin : i < rows
      · simp only [hmin, ↓reduceIte, bind_tc_ok]
        rw [hc]
        rw [matmul_blocked_kk_loop_inner_zero a b cols ii i c]
        step*
      · simp only [hmin, ↓reduceIte, bind_tc_ok]
        rw [hc]
        rw [matmul_blocked_kk_loop_inner_zero a b cols ii rows c]
        step*
        scalar_tac
    · simp only [hii, ↓reduceIte]
      simp_all only [not_lt, WP.spec_ok]
  · simp

theorem matmul_equiv_zero_inner
    (a b : Slice Std.I32) (rows cols : Std.Usize)
    (hRowsCols : rows.val * cols.val ≤ Usize.max)
    (hRowsBlock : rows.val + 256 ≤ Usize.max) :
    matmul_naive.matmul a b rows 0#usize cols =
      matmul_blocked.matmul a b rows 0#usize cols := by
  unfold matmul_naive.matmul matmul_blocked.matmul
  apply (bind_eq_iff _ _ _).mpr
  intro len hlen
  have hlenval : len.val = rows.val * cols.val := by
    have hspec : (rows * cols : Result Std.Usize) ⦃ out =>
        out.val = rows.val * cols.val ⦄ := by step*
    rw [hlen] at hspec
    simpa using hspec
  simp only [zero_matrix_equiv]
  apply (bind_eq_iff _ _ _).mpr
  intro c hc
  have hzeros := matmul_naive_zero_matrix_zeros len
  have hcn : matmul_naive.zero_matrix len = ok c := by
    rw [zero_matrix_equiv]; exact hc
  rw [hcn] at hzeros
  simp only [WP.spec_ok] at hzeros
  have hclen : c.length = rows.val * cols.val := by
    show c.v.length = rows.val * cols.val
    rw [hzeros, List.length_replicate, hlenval]
  have hczero : ∀ idx : Nat, idx < c.length → c.v[idx]! = 0#i32 := by
    intro idx hidx
    rw [hzeros]
    have : idx < len.val := by rw [hclen] at hidx; rw [hlenval]; exact hidx
    simp [this]
  rw [matmul_naive_loop0_inner_zero a b rows cols c hRowsCols hclen hczero]
  rw [matmul_blocked_loop0_inner_zero a b rows cols c hRowsBlock]

/-!
## General equivalence

For arbitrary inner > 0, both implementations compute the same matrix
when their checked-arithmetic operations succeed. We characterize the
"safe" inputs (where every product and partial sum fits in i32) and
prove both implementations equal the same row-major dot-product matrix.
-/

def MatmulSafe (a b : Slice Std.I32) (rows inner cols : Std.Usize) : Prop :=
  ∀ i j k : Nat, i < rows.val → j < cols.val → k < inner.val →
    I32.min ≤ a.v[i * inner.val + k]!.val * b.v[k * cols.val + j]!.val ∧
    a.v[i * inner.val + k]!.val * b.v[k * cols.val + j]!.val ≤ I32.max ∧
    I32.min ≤ dotPrefix a b inner.val cols.val i j (k+1) ∧
    dotPrefix a b inner.val cols.val i j (k+1) ≤ I32.max

theorem matmul_naive_inner_loop_spec_gen
    (a b : Slice Std.I32) (rows inner cols i j : Std.Usize)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hi : i.val < rows.val)
    (hj : j.val < cols.val)
    (hSafe : MatmulSafe a b rows inner cols)
    (k0 : Std.Usize) (acc : Std.I32)
    (hk0 : k0.val ≤ inner.val)
    (hAcc : acc.val = dotPrefix a b inner.val cols.val i.val j.val k0.val) :
    matmul_naive.matmul_loop0_loop0_loop0 a b inner cols i j acc k0 ⦃ out =>
      out.val = dotPrefix a b inner.val cols.val i.val j.val inner.val ⦄ := by
  obtain ⟨ha_len, hb_len, hrc⟩ := hShape
  unfold matmul_naive.matmul_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : Std.I32 × Std.Usize) => inner.val - x.2.val)
    (inv := fun ⟨acc', k'⟩ =>
      k'.val ≤ inner.val ∧
      acc'.val = dotPrefix a b inner.val cols.val i.val j.val k'.val)
  · intro ⟨acc', k'⟩ ⟨hkLe, hAccInv⟩
    unfold matmul_naive.matmul_loop0_loop0_loop0.body
    by_cases hk : k' < inner
    · simp only [hk, ↓reduceIte]
      have hkLt : k'.val < inner.val := by scalar_tac
      have ⟨hmulMin, hmulMax, hsumMin, hsumMax⟩ := hSafe i.val j.val k'.val hi hj hkLt
      have ha_max : a.length ≤ Usize.max := by scalar_tac
      have hb_max : b.length ≤ Usize.max := by scalar_tac
      have hi_inner : i.val * inner.val ≤ Usize.max := by
        have h1 : i.val * inner.val ≤ rows.val * inner.val :=
          Nat.mul_le_mul_right _ (le_of_lt hi)
        rw [← ha_len] at h1
        omega
      have ha_idx : i.val * inner.val + k'.val < a.length := by
        rw [ha_len]
        have : (i.val + 1) * inner.val ≤ rows.val * inner.val :=
          Nat.mul_le_mul_right _ hi
        have heq : (i.val + 1) * inner.val = i.val * inner.val + inner.val := by ring
        omega
      have hk_cols : k'.val * cols.val ≤ Usize.max := by
        have h1 : k'.val * cols.val ≤ inner.val * cols.val :=
          Nat.mul_le_mul_right _ (le_of_lt hkLt)
        rw [← hb_len] at h1
        omega
      have hb_idx : k'.val * cols.val + j.val < b.length := by
        rw [hb_len]
        have : (k'.val + 1) * cols.val ≤ inner.val * cols.val :=
          Nat.mul_le_mul_right _ hkLt
        have heq : (k'.val + 1) * cols.val = k'.val * cols.val + cols.val := by ring
        omega
      have hk_succ : k'.val + 1 ≤ Usize.max := by scalar_tac
      have hadd_min : I32.min ≤ acc'.val + a.v[i.val * inner.val + k'.val]!.val *
                                   b.v[k'.val * cols.val + j.val]!.val := by
        rw [hAccInv]
        have hsucc := dotPrefix_succ a b inner.val cols.val i.val j.val k'.val
        simp only [rowMajor] at hsucc
        rw [← hsucc]
        exact hsumMin
      have hadd_max : acc'.val + a.v[i.val * inner.val + k'.val]!.val *
                                   b.v[k'.val * cols.val + j.val]!.val ≤ I32.max := by
        rw [hAccInv]
        have hsucc := dotPrefix_succ a b inner.val cols.val i.val j.val k'.val
        simp only [rowMajor] at hsucc
        rw [← hsucc]
        exact hsumMax
      step*
      all_goals first
        | scalar_tac
        | (refine ⟨?_, ?_, ?_⟩
           · scalar_tac
           · have hsucc := dotPrefix_succ a b inner.val cols.val i.val j.val k'.val
             simp only [rowMajor] at hsucc
             simp_all
           · scalar_tac)
    · simp only [hk, ↓reduceIte, WP.spec_ok]
      have hkEq : k'.val = inner.val := by scalar_tac
      rw [hkEq] at hAccInv
      exact hAccInv
  · refine ⟨?_, ?_⟩
    · exact hk0
    · exact hAcc

theorem matmul_naive_inner_loop_spec
    (a b : Slice Std.I32) (rows inner cols i j : Std.Usize)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hi : i.val < rows.val)
    (hj : j.val < cols.val)
    (hSafe : MatmulSafe a b rows inner cols) :
    matmul_naive.matmul_loop0_loop0_loop0 a b inner cols i j 0#i32 0#usize ⦃ out =>
      out.val = dotPrefix a b inner.val cols.val i.val j.val inner.val ⦄ := by
  apply matmul_naive_inner_loop_spec_gen a b rows inner cols i j hShape hi hj hSafe
    0#usize 0#i32
  · simp
  · simp [dotPrefix]

/-- Inner loop result as a concrete `=`. -/
theorem matmul_naive_inner_loop_eq
    (a b : Slice Std.I32) (rows inner cols i j : Std.Usize)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hi : i.val < rows.val)
    (hj : j.val < cols.val)
    (hSafe : MatmulSafe a b rows inner cols) :
    ∃ sum : Std.I32,
      matmul_naive.matmul_loop0_loop0_loop0 a b inner cols i j 0#i32 0#usize = ok sum ∧
      sum.val = dotPrefix a b inner.val cols.val i.val j.val inner.val := by
  obtain ⟨sum, hm, hsum⟩ :=
    WP.spec_imp_exists (matmul_naive_inner_loop_spec a b rows inner cols i j
      hShape hi hj hSafe)
  exact ⟨sum, hm, hsum⟩

/-- After running naive's j-loop from j_start, row i has its [j_start..cols)
    cells filled with the dot-product values. Other positions are unchanged. -/
theorem matmul_naive_j_loop_spec
    (a b : Slice Std.I32) (rows inner cols i : Std.Usize)
    (c : alloc.vec.Vec Std.I32)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hi : i.val < rows.val)
    (hSafe : MatmulSafe a b rows inner cols)
    (hclen : c.length = rows.val * cols.val)
    (j_start : Std.Usize) (hjs : j_start.val ≤ cols.val) :
    matmul_naive.matmul_loop0_loop0 a b inner cols c i j_start ⦃ out =>
      out.length = c.length ∧
      (∀ j' : Nat, j_start.val ≤ j' → j' < cols.val →
        out.v[i.val * cols.val + j']!.val =
          dotPrefix a b inner.val cols.val i.val j' inner.val) ∧
      (∀ idx : Nat, idx < c.length →
        ¬(i.val * cols.val + j_start.val ≤ idx ∧
          idx < i.val * cols.val + cols.val) →
        out.v[idx]! = c.v[idx]!) ⦄ := by
  obtain ⟨ha_len, hb_len, hrc⟩ := hShape
  unfold matmul_naive.matmul_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => cols.val - x.2.val)
    (inv := fun ⟨cAcc, j⟩ =>
      cAcc.length = c.length ∧
      j_start.val ≤ j.val ∧ j.val ≤ cols.val ∧
      (∀ j' : Nat, j_start.val ≤ j' → j' < j.val →
        cAcc.v[i.val * cols.val + j']!.val =
          dotPrefix a b inner.val cols.val i.val j' inner.val) ∧
      (∀ idx : Nat, idx < c.length →
        ¬(i.val * cols.val + j_start.val ≤ idx ∧
          idx < i.val * cols.val + j.val) →
        cAcc.v[idx]! = c.v[idx]!))
  · intro ⟨cAcc, j⟩ ⟨hclen', hjs', hjLe, hFilled, hRest⟩
    unfold matmul_naive.matmul_loop0_loop0.body
    by_cases hj : j < cols
    · simp only [hj, ↓reduceIte]
      have hjLt : j.val < cols.val := by scalar_tac
      have ⟨_, hInnerEq⟩ : ∃ sum : Std.I32,
          matmul_naive.matmul_loop0_loop0_loop0 a b inner cols i j 0#i32 0#usize = ok sum ∧
          sum.val = dotPrefix a b inner.val cols.val i.val j.val inner.val := by
        obtain ⟨sum, hm, hsum⟩ := matmul_naive_inner_loop_eq a b rows inner cols i j
          ⟨ha_len, hb_len, hrc⟩ hi hjLt hSafe
        exact ⟨sum, hm, hsum⟩
      obtain ⟨sum, hSumOk, hSumVal⟩ := matmul_naive_inner_loop_eq a b rows inner cols i j
        ⟨ha_len, hb_len, hrc⟩ hi hjLt hSafe
      rw [hSumOk]
      have ha_max : a.length ≤ Usize.max := by scalar_tac
      have hi_cols : i.val * cols.val ≤ Usize.max := by
        have h1 : i.val * cols.val ≤ rows.val * cols.val :=
          Nat.mul_le_mul_right _ (le_of_lt hi)
        omega
      have hi_cols_j : i.val * cols.val + j.val < c.length := by
        rw [hclen]
        have h1 : (i.val + 1) * cols.val ≤ rows.val * cols.val :=
          Nat.mul_le_mul_right _ hi
        have heq : (i.val + 1) * cols.val = i.val * cols.val + cols.val := by ring
        omega
      have hi_cols_j' : i.val * cols.val + j.val < cAcc.length := by
        rw [hclen']; exact hi_cols_j
      have hjSucc : j.val + 1 ≤ Usize.max := by scalar_tac
      step*
      all_goals first
        | scalar_tac
        | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
           · simp_all
           · scalar_tac
           · scalar_tac
           · -- filled invariant
             intro j' hj'lo hj'hi
             by_cases heq : j' = j.val
             · subst heq
               simp_all [alloc.vec.Vec.set]
             · have : j' < j.val := by omega
               have := hFilled j' hj'lo this
               simp_all [alloc.vec.Vec.set]
           · -- rest invariant
             intro idx hidx hnotIn
             by_cases heq : idx = i.val * cols.val + j.val
             · exfalso
               apply hnotIn
               refine ⟨?_, ?_⟩ <;> omega
             · have hRestApp := hRest idx hidx (by
                 intro ⟨h1, h2⟩
                 apply hnotIn
                 refine ⟨h1, ?_⟩
                 omega)
               -- goal: (x✝ sum).v[idx]! = c.v[idx]!
               -- where x✝ = cAcc.set i2 (post hyp)
               simp_all [alloc.vec.Vec.set]
               -- goal now: ((↑cAcc).set _ _)[idx] = (↑c)[idx]
               rw [List.getElem_set_of_ne (Ne.symm heq)]
               exact hRestApp
           · scalar_tac)
    · simp only [hj, ↓reduceIte, WP.spec_ok]
      have hjEq : j.val = cols.val := by scalar_tac
      refine ⟨hclen', ?_, ?_⟩
      · intro j' hjs'' hj'lt
        rw [← hjEq] at hj'lt
        exact hFilled j' hjs'' hj'lt
      · intro idx hidx hnotIn
        apply hRest idx hidx
        intro ⟨h1, h2⟩
        apply hnotIn
        refine ⟨h1, ?_⟩
        omega
  · refine ⟨rfl, ?_, hjs, ?_, ?_⟩
    · scalar_tac
    · intro j' hjs' hj'lt
      omega
    · intro idx hidx hnotIn
      rfl

theorem matmul_naive_j_loop_eq
    (a b : Slice Std.I32) (rows inner cols i : Std.Usize)
    (c : alloc.vec.Vec Std.I32)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hi : i.val < rows.val)
    (hSafe : MatmulSafe a b rows inner cols)
    (hclen : c.length = rows.val * cols.val) :
    ∃ cOut : alloc.vec.Vec Std.I32,
      matmul_naive.matmul_loop0_loop0 a b inner cols c i 0#usize = ok cOut ∧
      cOut.length = c.length ∧
      (∀ j' : Nat, j' < cols.val →
        cOut.v[i.val * cols.val + j']!.val =
          dotPrefix a b inner.val cols.val i.val j' inner.val) ∧
      (∀ idx : Nat, idx < c.length →
        ¬(i.val * cols.val ≤ idx ∧ idx < i.val * cols.val + cols.val) →
        cOut.v[idx]! = c.v[idx]!) := by
  obtain ⟨cOut, hOk, hclen', hFill, hRest⟩ :=
    WP.spec_imp_exists
      (matmul_naive_j_loop_spec a b rows inner cols i c hShape hi hSafe hclen
        0#usize (by simp))
  refine ⟨cOut, hOk, hclen', ?_, ?_⟩
  · intro j' hj'lt
    exact hFill j' (by simp) hj'lt
  · intro idx hidx hnotIn
    apply hRest idx hidx
    intro ⟨h1, h2⟩
    apply hnotIn
    refine ⟨?_, h2⟩
    have : i.val * cols.val + 0 ≤ idx := by simpa using h1
    omega

theorem matmul_naive_i_loop_spec
    (a b : Slice Std.I32) (rows inner cols : Std.Usize)
    (c : alloc.vec.Vec Std.I32)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hSafe : MatmulSafe a b rows inner cols)
    (hclen : c.length = rows.val * cols.val) :
    matmul_naive.matmul_loop0 a b rows inner cols c 0#usize ⦃ out =>
      out.length = c.length ∧
      (∀ i' j' : Nat, i' < rows.val → j' < cols.val →
        out.v[i' * cols.val + j']!.val =
          dotPrefix a b inner.val cols.val i' j' inner.val) ⦄ := by
  unfold matmul_naive.matmul_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => rows.val - x.2.val)
    (inv := fun ⟨cAcc, i⟩ =>
      cAcc.length = c.length ∧
      i.val ≤ rows.val ∧
      (∀ i' j' : Nat, i' < i.val → j' < cols.val →
        cAcc.v[i' * cols.val + j']!.val =
          dotPrefix a b inner.val cols.val i' j' inner.val))
  · intro ⟨cAcc, i⟩ ⟨hclen', hiLe, hFilled⟩
    unfold matmul_naive.matmul_loop0.body
    by_cases hi : i < rows
    · simp only [hi, ↓reduceIte]
      have hiLt : i.val < rows.val := by scalar_tac
      have hcAcc_len : cAcc.length = rows.val * cols.val := by rw [hclen']; exact hclen
      obtain ⟨cAcc1, hOk, hclen1, hFill1, hRest1⟩ :=
        matmul_naive_j_loop_eq a b rows inner cols i cAcc hShape hiLt hSafe hcAcc_len
      rw [hOk]
      have hiSucc : i.val + 1 ≤ Usize.max := by scalar_tac
      step*
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hclen1]; exact hclen'
      · scalar_tac
      · intro i' j' hi'lt hj'lt
        by_cases heq : i' = i.val
        · subst heq
          exact hFill1 j' hj'lt
        · have hi'lt' : i' < i.val := by omega
          have hOld := hFilled i' j' hi'lt' hj'lt
          have hCAccAt : i' * cols.val + j' < c.length := by
            rw [hclen]
            have h1 : (i' + 1) * cols.val ≤ rows.val * cols.val :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : (i' + 1) * cols.val = i' * cols.val + cols.val := by ring
            omega
          have hCAccAt' : i' * cols.val + j' < cAcc.length := by
            rw [hclen']; exact hCAccAt
          have hRestArg : ¬(i.val * cols.val ≤ i' * cols.val + j' ∧
                            i' * cols.val + j' < i.val * cols.val + cols.val) := by
            intro ⟨h1, h2⟩
            have h3 : (i' + 1) * cols.val ≤ i.val * cols.val :=
              Nat.mul_le_mul_right _ (by omega)
            have h4 : (i' + 1) * cols.val = i' * cols.val + cols.val := by ring
            omega
          have hRestEq : cAcc1.v[i' * cols.val + j']! = cAcc.v[i' * cols.val + j']! :=
            hRest1 (i' * cols.val + j') hCAccAt' hRestArg
          rw [hRestEq]
          exact hOld
      · scalar_tac
    · simp only [hi, ↓reduceIte, WP.spec_ok]
      have hiEq : i.val = rows.val := by scalar_tac
      refine ⟨hclen', ?_⟩
      intro i' j' hi'lt hj'lt
      apply hFilled
      · rw [hiEq]; exact hi'lt
      · exact hj'lt
  · refine ⟨rfl, ?_, ?_⟩
    · simp
    · intro i' j' hi'lt hj'lt
      simp at hi'lt

theorem matmul_naive_i_loop_eq
    (a b : Slice Std.I32) (rows inner cols : Std.Usize)
    (c : alloc.vec.Vec Std.I32)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hSafe : MatmulSafe a b rows inner cols)
    (hclen : c.length = rows.val * cols.val) :
    ∃ out : alloc.vec.Vec Std.I32,
      matmul_naive.matmul_loop0 a b rows inner cols c 0#usize = ok out ∧
      out.length = c.length ∧
      (∀ i' j' : Nat, i' < rows.val → j' < cols.val →
        out.v[i' * cols.val + j']!.val =
          dotPrefix a b inner.val cols.val i' j' inner.val) := by
  obtain ⟨out, hOk, hLen, hFill⟩ := WP.spec_imp_exists
    (matmul_naive_i_loop_spec a b rows inner cols c hShape hSafe hclen)
  exact ⟨out, hOk, hLen, hFill⟩

/-! ## Blocked side specs -/

/-- Innermost j-loop in blocked: processes j ∈ [j_start, j_end), updating
    c[c_row + j] += a_value * b[b_row + j]. -/
theorem matmul_blocked_inner_j_loop_spec
    (b : Slice Std.I32) (c : alloc.vec.Vec Std.I32)
    (j_end c_row : Std.Usize) (a_value : Std.I32) (b_row : Std.Usize)
    (j_start : Std.Usize)
    (hjs : j_start.val ≤ j_end.val)
    (hbBound : b_row.val + j_end.val ≤ Usize.max)
    (hcBound : c_row.val + j_end.val ≤ Usize.max)
    (hbIdx : b_row.val + j_end.val ≤ b.length)
    (hcIdx : c_row.val + j_end.val ≤ c.length)
    (hMulFits : ∀ j : Nat, j_start.val ≤ j → j < j_end.val →
      I32.min ≤ a_value.val * b.v[b_row.val + j]!.val ∧
      a_value.val * b.v[b_row.val + j]!.val ≤ I32.max)
    (hAddFits : ∀ j : Nat, j_start.val ≤ j → j < j_end.val →
      I32.min ≤ c.v[c_row.val + j]!.val + a_value.val * b.v[b_row.val + j]!.val ∧
      c.v[c_row.val + j]!.val + a_value.val * b.v[b_row.val + j]!.val ≤ I32.max) :
    matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0_loop0
        b c j_end c_row a_value b_row j_start ⦃ out =>
      out.length = c.length ∧
      (∀ j : Nat, j_start.val ≤ j → j < j_end.val →
        out.v[c_row.val + j]!.val =
          c.v[c_row.val + j]!.val + a_value.val * b.v[b_row.val + j]!.val) ∧
      (∀ idx : Nat, idx < c.length →
        ¬(c_row.val + j_start.val ≤ idx ∧ idx < c_row.val + j_end.val) →
        out.v[idx]! = c.v[idx]!) ⦄ := by
  unfold matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => j_end.val - x.2.val)
    (inv := fun ⟨cAcc, j⟩ =>
      cAcc.length = c.length ∧
      j_start.val ≤ j.val ∧ j.val ≤ j_end.val ∧
      (∀ j' : Nat, j_start.val ≤ j' → j' < j.val →
        cAcc.v[c_row.val + j']!.val =
          c.v[c_row.val + j']!.val + a_value.val * b.v[b_row.val + j']!.val) ∧
      (∀ idx : Nat, idx < c.length →
        ¬(c_row.val + j_start.val ≤ idx ∧ idx < c_row.val + j.val) →
        cAcc.v[idx]! = c.v[idx]!))
  · intro ⟨cAcc, j⟩ ⟨hclen', hjs', hjLe, hFilled, hRest⟩
    unfold matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0_loop0.body
    by_cases hj : j < j_end
    · simp only [hj, ↓reduceIte]
      have hjLt : j.val < j_end.val := by scalar_tac
      have hbBoundJ : b_row.val + j.val ≤ Usize.max := by omega
      have hbIdxJ : b_row.val + j.val < b.length := by omega
      have hcBoundJ : c_row.val + j.val ≤ Usize.max := by omega
      have hcIdxJ : c_row.val + j.val < c.length := by omega
      have hcIdxJ' : c_row.val + j.val < cAcc.length := by rw [hclen']; exact hcIdxJ
      have ⟨hmulMin, hmulMax⟩ := hMulFits j.val hjs' hjLt
      have ⟨haddMin, haddMax⟩ := hAddFits j.val hjs' hjLt
      have hcAccAt : cAcc.v[c_row.val + j.val]! = c.v[c_row.val + j.val]! := by
        apply hRest
        · exact hcIdxJ
        · intro ⟨_, h2⟩; omega
      have hjSucc : j.val + 1 ≤ Usize.max := by scalar_tac
      have hadd_min' : I32.min ≤ cAcc.v[c_row.val + j.val]!.val +
                                    a_value.val * b.v[b_row.val + j.val]!.val := by
        rw [hcAccAt]; exact haddMin
      have hadd_max' : cAcc.v[c_row.val + j.val]!.val +
                          a_value.val * b.v[b_row.val + j.val]!.val ≤ I32.max := by
        rw [hcAccAt]; exact haddMax
      step*
      all_goals first
        | scalar_tac
        | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
           · simp_all
           · scalar_tac
           · scalar_tac
           · -- filled invariant for j+1
             intro j' hj'lo hj'hi
             by_cases heq : j' = j.val
             · subst heq
               simp_all [alloc.vec.Vec.set]
             · have : j' < j.val := by omega
               have hOld := hFilled j' hj'lo this
               simp_all [alloc.vec.Vec.set]
           · -- rest invariant
             intro idx hidx hnotIn
             by_cases heq : idx = c_row.val + j.val
             · exfalso
               apply hnotIn
               refine ⟨?_, ?_⟩ <;> omega
             · have hRestApp := hRest idx hidx (by
                 intro ⟨h1, h2⟩
                 apply hnotIn
                 refine ⟨h1, ?_⟩
                 omega)
               simp_all [alloc.vec.Vec.set]
               rw [List.getElem_set_of_ne (Ne.symm heq)]
               exact hRestApp
           · scalar_tac)
    · simp only [hj, ↓reduceIte, WP.spec_ok]
      have hjEq : j.val = j_end.val := by scalar_tac
      refine ⟨hclen', ?_, ?_⟩
      · intro j' hj'lo hj'hi
        rw [← hjEq] at hj'hi
        exact hFilled j' hj'lo hj'hi
      · intro idx hidx hnotIn
        apply hRest idx hidx
        intro ⟨h1, h2⟩
        apply hnotIn
        refine ⟨h1, ?_⟩
        omega
  · refine ⟨rfl, le_refl _, hjs, ?_, ?_⟩
    · intro j' hj'lo hj'hi
      omega
    · intro idx hidx hnotIn
      rfl

theorem matmul_blocked_inner_j_loop_eq
    (b : Slice Std.I32) (c : alloc.vec.Vec Std.I32)
    (j_end c_row : Std.Usize) (a_value : Std.I32) (b_row : Std.Usize)
    (j_start : Std.Usize)
    (hjs : j_start.val ≤ j_end.val)
    (hbBound : b_row.val + j_end.val ≤ Usize.max)
    (hcBound : c_row.val + j_end.val ≤ Usize.max)
    (hbIdx : b_row.val + j_end.val ≤ b.length)
    (hcIdx : c_row.val + j_end.val ≤ c.length)
    (hMulFits : ∀ j : Nat, j_start.val ≤ j → j < j_end.val →
      I32.min ≤ a_value.val * b.v[b_row.val + j]!.val ∧
      a_value.val * b.v[b_row.val + j]!.val ≤ I32.max)
    (hAddFits : ∀ j : Nat, j_start.val ≤ j → j < j_end.val →
      I32.min ≤ c.v[c_row.val + j]!.val + a_value.val * b.v[b_row.val + j]!.val ∧
      c.v[c_row.val + j]!.val + a_value.val * b.v[b_row.val + j]!.val ≤ I32.max) :
    ∃ out : alloc.vec.Vec Std.I32,
      matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0_loop0
          b c j_end c_row a_value b_row j_start = ok out ∧
      out.length = c.length ∧
      (∀ j : Nat, j_start.val ≤ j → j < j_end.val →
        out.v[c_row.val + j]!.val =
          c.v[c_row.val + j]!.val + a_value.val * b.v[b_row.val + j]!.val) ∧
      (∀ idx : Nat, idx < c.length →
        ¬(c_row.val + j_start.val ≤ idx ∧ idx < c_row.val + j_end.val) →
        out.v[idx]! = c.v[idx]!) := by
  obtain ⟨out, hOk, hLen, hFill, hRest⟩ := WP.spec_imp_exists
    (matmul_blocked_inner_j_loop_spec b c j_end c_row a_value b_row j_start
      hjs hbBound hcBound hbIdx hcIdx hMulFits hAddFits)
  exact ⟨out, hOk, hLen, hFill, hRest⟩

/-- The k-loop in blocked: for fixed iRow (with a_row = iRow*inner, c_row = iRow*cols),
    iterate k ∈ [k_start, k_end) calling the j-loop on each. After this loop,
    each cell c[c_row+j] for j ∈ [jj, j_end) advances from dotPrefix(...k_start)
    to dotPrefix(...k_end). -/
theorem matmul_blocked_k_loop_spec
    (a b : Slice Std.I32) (rows inner cols : Std.Usize)
    (c : alloc.vec.Vec Std.I32)
    (k_end jj j_end a_row c_row : Std.Usize)
    (iRow : Nat)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hi : iRow < rows.val)
    (hSafe : MatmulSafe a b rows inner cols)
    (hARow : a_row.val = iRow * inner.val)
    (hCRow : c_row.val = iRow * cols.val)
    (k_start : Std.Usize)
    (hks : k_start.val ≤ k_end.val)
    (hke : k_end.val ≤ inner.val)
    (hje : j_end.val ≤ cols.val)
    (hjj : jj.val ≤ j_end.val)
    (hclen : c.length = rows.val * cols.val)
    (hcInit : ∀ j : Nat, jj.val ≤ j → j < j_end.val →
      c.v[c_row.val + j]!.val = dotPrefix a b inner.val cols.val iRow j k_start.val) :
    matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0
        a b cols c k_end jj j_end a_row c_row k_start ⦃ out =>
      out.length = c.length ∧
      (∀ j : Nat, jj.val ≤ j → j < j_end.val →
        out.v[c_row.val + j]!.val =
          dotPrefix a b inner.val cols.val iRow j k_end.val) ∧
      (∀ idx : Nat, idx < c.length →
        ¬(c_row.val + jj.val ≤ idx ∧ idx < c_row.val + j_end.val) →
        out.v[idx]! = c.v[idx]!) ⦄ := by
  obtain ⟨ha_len, hb_len, hrc⟩ := hShape
  have ha_max : a.length ≤ Usize.max := by scalar_tac
  have hb_max : b.length ≤ Usize.max := by scalar_tac
  have hc_jend_max : c_row.val + j_end.val ≤ Usize.max := by
    rw [hCRow]
    have h1 : (iRow + 1) * cols.val ≤ rows.val * cols.val :=
      Nat.mul_le_mul_right _ hi
    have h2 : (iRow + 1) * cols.val = iRow * cols.val + cols.val := by ring
    omega
  have hc_jend_c : c_row.val + j_end.val ≤ c.length := by
    rw [hclen, hCRow]
    have h1 : (iRow + 1) * cols.val ≤ rows.val * cols.val :=
      Nat.mul_le_mul_right _ hi
    have h2 : (iRow + 1) * cols.val = iRow * cols.val + cols.val := by ring
    omega
  unfold matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => k_end.val - x.2.val)
    (inv := fun ⟨cAcc, k⟩ =>
      cAcc.length = c.length ∧
      k_start.val ≤ k.val ∧ k.val ≤ k_end.val ∧
      (∀ j : Nat, jj.val ≤ j → j < j_end.val →
        cAcc.v[c_row.val + j]!.val =
          dotPrefix a b inner.val cols.val iRow j k.val) ∧
      (∀ idx : Nat, idx < c.length →
        ¬(c_row.val + jj.val ≤ idx ∧ idx < c_row.val + j_end.val) →
        cAcc.v[idx]! = c.v[idx]!))
  · intro ⟨cAcc, k⟩ ⟨hclen', hks', hkLe, hFilled, hRest⟩
    unfold matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0.body
    by_cases hk : k < k_end
    · simp only [hk, ↓reduceIte]
      have hkLt : k.val < k_end.val := by scalar_tac
      have hkInner : k.val < inner.val := by omega
      have ha_row_k : a_row.val + k.val ≤ Usize.max := by
        rw [hARow]
        have h1 : (iRow + 1) * inner.val ≤ rows.val * inner.val :=
          Nat.mul_le_mul_right _ hi
        have h2 : (iRow + 1) * inner.val = iRow * inner.val + inner.val := by ring
        omega
      have ha_idx : a_row.val + k.val < a.length := by
        rw [hARow, ha_len]
        have h1 : (iRow + 1) * inner.val ≤ rows.val * inner.val :=
          Nat.mul_le_mul_right _ hi
        have h2 : (iRow + 1) * inner.val = iRow * inner.val + inner.val := by ring
        omega
      have hk_cols : k.val * cols.val ≤ Usize.max := by
        have h1 : k.val * cols.val ≤ inner.val * cols.val :=
          Nat.mul_le_mul_right _ (le_of_lt hkInner)
        have h2 : inner.val * cols.val = b.length := hb_len.symm
        omega
      have hb_kjend_max : k.val * cols.val + j_end.val ≤ Usize.max := by
        have h1 : (k.val + 1) * cols.val ≤ inner.val * cols.val :=
          Nat.mul_le_mul_right _ hkInner
        have h2 : (k.val + 1) * cols.val = k.val * cols.val + cols.val := by ring
        have h3 : inner.val * cols.val = b.length := hb_len.symm
        omega
      have hb_kjend_b : k.val * cols.val + j_end.val ≤ b.length := by
        rw [hb_len]
        have h1 : (k.val + 1) * cols.val ≤ inner.val * cols.val :=
          Nat.mul_le_mul_right _ hkInner
        have h2 : (k.val + 1) * cols.val = k.val * cols.val + cols.val := by ring
        omega
      have hk_succ : k.val + 1 ≤ Usize.max := by scalar_tac
      have hc_jend_acc : c_row.val + j_end.val ≤ cAcc.length := by
        rw [hclen']; exact hc_jend_c
      step
      step
      step
      -- apply inner j-loop
      have ha_value_eq : a_value = a.v[a_row.val + k.val]! := by
        rw [a_value_post]
        simp [i_post]
      have hb_row_eq : b_row.val = k.val * cols.val := b_row_post
      have hMulFitsJ : ∀ j : Nat, jj.val ≤ j → j < j_end.val →
          I32.min ≤ a_value.val * b.v[b_row.val + j]!.val ∧
          a_value.val * b.v[b_row.val + j]!.val ≤ I32.max := by
        intro j hjlo hjhi
        rw [hb_row_eq]
        have hjcols : j < cols.val := by omega
        have ⟨h1, h2, _, _⟩ := hSafe iRow j k.val hi hjcols hkInner
        rw [ha_value_eq, hARow]
        exact ⟨h1, h2⟩
      have hAddFitsJ : ∀ j : Nat, jj.val ≤ j → j < j_end.val →
          I32.min ≤ cAcc.v[c_row.val + j]!.val +
                      a_value.val * b.v[b_row.val + j]!.val ∧
          cAcc.v[c_row.val + j]!.val + a_value.val * b.v[b_row.val + j]!.val
            ≤ I32.max := by
        intro j hjlo hjhi
        have hjcols : j < cols.val := by omega
        have hCAccAtJ : cAcc.v[c_row.val + j]!.val =
            dotPrefix a b inner.val cols.val iRow j k.val :=
          hFilled j hjlo hjhi
        rw [hb_row_eq, ha_value_eq, hARow]
        rw [hCAccAtJ]
        have hsucc := dotPrefix_succ a b inner.val cols.val iRow j k.val
        simp only [rowMajor] at hsucc
        rw [← hsucc]
        have ⟨_, _, h3, h4⟩ := hSafe iRow j k.val hi hjcols hkInner
        exact ⟨h3, h4⟩
      obtain ⟨cAcc1, hOk1, hLen1, hFill1, hRest1⟩ :=
        matmul_blocked_inner_j_loop_eq b cAcc j_end c_row a_value b_row jj
          hjj
          (by rw [hb_row_eq]; exact hb_kjend_max)
          hc_jend_max
          (by rw [hb_row_eq]; exact hb_kjend_b)
          hc_jend_acc hMulFitsJ hAddFitsJ
      rw [hOk1]
      step
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hLen1]; exact hclen'
      · scalar_tac
      · scalar_tac
      · -- filled invariant for k+1
        intro j hjlo hjhi
        have hCAcc1AtJ : cAcc1.v[c_row.val + j]!.val =
            cAcc.v[c_row.val + j]!.val +
              a_value.val * b.v[b_row.val + j]!.val :=
          hFill1 j hjlo hjhi
        rw [hCAcc1AtJ]
        rw [hFilled j hjlo hjhi]
        rw [hb_row_eq, ha_value_eq, hARow]
        have hsucc := dotPrefix_succ a b inner.val cols.val iRow j k.val
        simp only [rowMajor] at hsucc
        rw [← hsucc]
        congr 1
        scalar_tac
      · -- rest invariant
        intro idx hidx hnotIn
        have hCAccAtIdx : cAcc.v[idx]! = c.v[idx]! := hRest idx hidx hnotIn
        have hidxAcc : idx < cAcc.length := by rw [hclen']; exact hidx
        have hRest1At : cAcc1.v[idx]! = cAcc.v[idx]! :=
          hRest1 idx hidxAcc (by
            intro ⟨h1, h2⟩
            apply hnotIn
            refine ⟨?_, ?_⟩ <;> omega)
        rw [hRest1At]; exact hCAccAtIdx
      · scalar_tac
    · simp only [hk, ↓reduceIte, WP.spec_ok]
      have hkEq : k.val = k_end.val := by scalar_tac
      refine ⟨hclen', ?_, hRest⟩
      intro j hjlo hjhi
      rw [← hkEq]
      exact hFilled j hjlo hjhi
  · refine ⟨rfl, le_refl _, hks, ?_, ?_⟩
    · intro j hjlo hjhi
      exact hcInit j hjlo hjhi
    · intro idx hidx hnotIn
      rfl

theorem matmul_blocked_k_loop_eq
    (a b : Slice Std.I32) (rows inner cols : Std.Usize)
    (c : alloc.vec.Vec Std.I32)
    (k_end jj j_end a_row c_row : Std.Usize)
    (iRow : Nat)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hi : iRow < rows.val)
    (hSafe : MatmulSafe a b rows inner cols)
    (hARow : a_row.val = iRow * inner.val)
    (hCRow : c_row.val = iRow * cols.val)
    (k_start : Std.Usize)
    (hks : k_start.val ≤ k_end.val)
    (hke : k_end.val ≤ inner.val)
    (hje : j_end.val ≤ cols.val)
    (hjj : jj.val ≤ j_end.val)
    (hclen : c.length = rows.val * cols.val)
    (hcInit : ∀ j : Nat, jj.val ≤ j → j < j_end.val →
      c.v[c_row.val + j]!.val = dotPrefix a b inner.val cols.val iRow j k_start.val) :
    ∃ out : alloc.vec.Vec Std.I32,
      matmul_blocked.matmul_loop0_loop0_loop0_loop0_loop0
          a b cols c k_end jj j_end a_row c_row k_start = ok out ∧
      out.length = c.length ∧
      (∀ j : Nat, jj.val ≤ j → j < j_end.val →
        out.v[c_row.val + j]!.val =
          dotPrefix a b inner.val cols.val iRow j k_end.val) ∧
      (∀ idx : Nat, idx < c.length →
        ¬(c_row.val + jj.val ≤ idx ∧ idx < c_row.val + j_end.val) →
        out.v[idx]! = c.v[idx]!) := by
  obtain ⟨out, hOk, hLen, hFill, hRest⟩ := WP.spec_imp_exists
    (matmul_blocked_k_loop_spec a b rows inner cols c k_end jj j_end a_row c_row
      iRow hShape hi hSafe hARow hCRow k_start hks hke hje hjj hclen hcInit)
  exact ⟨out, hOk, hLen, hFill, hRest⟩

/-- The blocked i-loop. Iterates i ∈ [i_start, i_end), filling each row with
    one block's k contribution. -/
theorem matmul_blocked_i_loop_spec
    (a b : Slice Std.I32) (rows inner cols : Std.Usize)
    (c : alloc.vec.Vec Std.I32)
    (i_end kk k_end jj j_end : Std.Usize)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hSafe : MatmulSafe a b rows inner cols)
    (hkk : kk.val ≤ k_end.val)
    (hke : k_end.val ≤ inner.val)
    (hjj : jj.val ≤ j_end.val)
    (hje : j_end.val ≤ cols.val)
    (hie : i_end.val ≤ rows.val)
    (hclen : c.length = rows.val * cols.val)
    (i_start : Std.Usize)
    (his : i_start.val ≤ i_end.val)
    (hcInit : ∀ iRow : Nat, i_start.val ≤ iRow → iRow < i_end.val →
      ∀ j : Nat, jj.val ≤ j → j < j_end.val →
        c.v[iRow * cols.val + j]!.val =
          dotPrefix a b inner.val cols.val iRow j kk.val) :
    matmul_blocked.matmul_loop0_loop0_loop0_loop0
        a b inner cols c i_end kk k_end jj j_end i_start ⦃ out =>
      out.length = c.length ∧
      (∀ iRow : Nat, i_start.val ≤ iRow → iRow < i_end.val →
        ∀ j : Nat, jj.val ≤ j → j < j_end.val →
          out.v[iRow * cols.val + j]!.val =
            dotPrefix a b inner.val cols.val iRow j k_end.val) ∧
      (∀ idx : Nat, idx < c.length →
        (∀ iRow : Nat, i_start.val ≤ iRow → iRow < i_end.val →
          ¬(iRow * cols.val + jj.val ≤ idx ∧ idx < iRow * cols.val + j_end.val)) →
        out.v[idx]! = c.v[idx]!) ⦄ := by
  obtain ⟨ha_len, hb_len, hrc⟩ := hShape
  unfold matmul_blocked.matmul_loop0_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => i_end.val - x.2.val)
    (inv := fun ⟨cAcc, i⟩ =>
      cAcc.length = c.length ∧
      i_start.val ≤ i.val ∧ i.val ≤ i_end.val ∧
      (∀ iRow : Nat, i_start.val ≤ iRow → iRow < i.val →
        ∀ j : Nat, jj.val ≤ j → j < j_end.val →
          cAcc.v[iRow * cols.val + j]!.val =
            dotPrefix a b inner.val cols.val iRow j k_end.val) ∧
      (∀ iRow : Nat, i.val ≤ iRow → iRow < i_end.val →
        ∀ j : Nat, jj.val ≤ j → j < j_end.val →
          cAcc.v[iRow * cols.val + j]!.val =
            dotPrefix a b inner.val cols.val iRow j kk.val) ∧
      (∀ idx : Nat, idx < c.length →
        (∀ iRow : Nat, i_start.val ≤ iRow → iRow < i_end.val →
          ¬(iRow * cols.val + jj.val ≤ idx ∧ idx < iRow * cols.val + j_end.val)) →
        cAcc.v[idx]! = c.v[idx]!))
  · intro ⟨cAcc, i⟩ ⟨hclen', his', hiLe, hFilled, hUnfilled, hRest⟩
    unfold matmul_blocked.matmul_loop0_loop0_loop0_loop0.body
    by_cases hi : i < i_end
    · simp only [hi, ↓reduceIte]
      have hiLt : i.val < i_end.val := by scalar_tac
      have hiRows : i.val < rows.val := by omega
      have hi_inner : i.val * inner.val ≤ Usize.max := by
        have h1 : i.val * inner.val ≤ rows.val * inner.val :=
          Nat.mul_le_mul_right _ (le_of_lt hiRows)
        rw [← ha_len] at h1
        have h2 : a.length ≤ Usize.max := by scalar_tac
        omega
      have hi_cols : i.val * cols.val ≤ Usize.max := by
        have h1 : i.val * cols.val ≤ rows.val * cols.val :=
          Nat.mul_le_mul_right _ (le_of_lt hiRows)
        omega
      have hi_succ : i.val + 1 ≤ Usize.max := by scalar_tac
      step
      step
      -- a_row.val = i.val * inner.val, c_row.val = i.val * cols.val
      -- now invoke k-loop spec
      have hARow : a_row.val = i.val * inner.val := a_row_post
      have hCRow : c_row.val = i.val * cols.val := c_row_post
      have hcAccInit : ∀ j : Nat, jj.val ≤ j → j < j_end.val →
          cAcc.v[c_row.val + j]!.val =
            dotPrefix a b inner.val cols.val i.val j kk.val := by
        intro j hjlo hjhi
        rw [hCRow]
        exact hUnfilled i.val (le_refl _) hiLt j hjlo hjhi
      have hcAccLenFull : cAcc.length = rows.val * cols.val := by
        rw [hclen']; exact hclen
      obtain ⟨cAcc1, hOk1, hLen1, hFill1, hRest1⟩ :=
        matmul_blocked_k_loop_eq a b rows inner cols cAcc k_end jj j_end a_row c_row
          i.val ⟨ha_len, hb_len, hrc⟩ hiRows hSafe hARow hCRow kk hkk hke hje hjj
          hcAccLenFull hcAccInit
      rw [hOk1]
      step
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hLen1]; exact hclen'
      · scalar_tac
      · scalar_tac
      · -- filled invariant for i.val + 1
        intro iRow hiRowLo hiRowHi j hjlo hjhi
        by_cases heq : iRow = i.val
        · subst heq
          rw [← hCRow]
          exact hFill1 j hjlo hjhi
        · have hiRowLt : iRow < i.val := by omega
          have hOldFilled := hFilled iRow hiRowLo hiRowLt j hjlo hjhi
          -- cAcc1[iRow*cols+j] = cAcc[iRow*cols+j] (different row)
          have hidxAcc : iRow * cols.val + j < cAcc.length := by
            rw [hclen', hclen]
            have h1 : (iRow + 1) * cols.val ≤ rows.val * cols.val :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : (iRow + 1) * cols.val = iRow * cols.val + cols.val := by ring
            omega
          have hRestArg : ¬(c_row.val + jj.val ≤ iRow * cols.val + j ∧
                            iRow * cols.val + j < c_row.val + j_end.val) := by
            intro ⟨h1, h2⟩
            rw [hCRow] at h1 h2
            have h3 : (iRow + 1) * cols.val ≤ i.val * cols.val :=
              Nat.mul_le_mul_right _ (by omega)
            have h4 : (iRow + 1) * cols.val = iRow * cols.val + cols.val := by ring
            omega
          have hRest1Eq := hRest1 (iRow * cols.val + j) hidxAcc hRestArg
          rw [hRest1Eq]
          exact hOldFilled
      · -- unfilled invariant for [i+1, i_end)
        intro iRow hiRowLo hiRowHi j hjlo hjhi
        have hiRowGt : iRow > i.val := by scalar_tac
        have hOldUnfilled := hUnfilled iRow (by omega) hiRowHi j hjlo hjhi
        have hidxAcc : iRow * cols.val + j < cAcc.length := by
          rw [hclen', hclen]
          have h1 : (iRow + 1) * cols.val ≤ rows.val * cols.val :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : (iRow + 1) * cols.val = iRow * cols.val + cols.val := by ring
          omega
        have hRestArg : ¬(c_row.val + jj.val ≤ iRow * cols.val + j ∧
                          iRow * cols.val + j < c_row.val + j_end.val) := by
          intro ⟨h1, h2⟩
          rw [hCRow] at h1 h2
          have h3 : i.val * cols.val + cols.val ≤ iRow * cols.val := by
            have h1' : (i.val + 1) * cols.val ≤ iRow * cols.val :=
              Nat.mul_le_mul_right _ (by omega)
            have h2' : (i.val + 1) * cols.val = i.val * cols.val + cols.val := by ring
            omega
          omega
        have hRest1Eq := hRest1 (iRow * cols.val + j) hidxAcc hRestArg
        rw [hRest1Eq]
        exact hOldUnfilled
      · -- rest invariant
        intro idx hidx hnotIn
        have hRestApp := hRest idx hidx hnotIn
        have hidxAcc : idx < cAcc.length := by rw [hclen']; exact hidx
        have hRest1Arg : ¬(c_row.val + jj.val ≤ idx ∧ idx < c_row.val + j_end.val) := by
          intro ⟨h1, h2⟩
          have hI : ¬(i.val * cols.val + jj.val ≤ idx ∧
                     idx < i.val * cols.val + j_end.val) :=
            hnotIn i.val his' hiLt
          rw [hCRow] at h1 h2
          exact hI ⟨h1, h2⟩
        have hRest1At := hRest1 idx hidxAcc hRest1Arg
        rw [hRest1At]; exact hRestApp
      · scalar_tac
    · simp only [hi, ↓reduceIte, WP.spec_ok]
      have hiEq : i.val = i_end.val := by scalar_tac
      refine ⟨hclen', ?_, hRest⟩
      intro iRow hiRowLo hiRowHi j hjlo hjhi
      apply hFilled
      · exact hiRowLo
      · rw [hiEq]; exact hiRowHi
      · exact hjlo
      · exact hjhi
  · refine ⟨rfl, le_refl _, his, ?_, ?_, ?_⟩
    · intro iRow hiRowLo hiRowHi j hjlo hjhi
      omega
    · intro iRow hiRowLo hiRowHi j hjlo hjhi
      exact hcInit iRow hiRowLo hiRowHi j hjlo hjhi
    · intro idx hidx hnotIn
      rfl

theorem matmul_blocked_i_loop_eq
    (a b : Slice Std.I32) (rows inner cols : Std.Usize)
    (c : alloc.vec.Vec Std.I32)
    (i_end kk k_end jj j_end : Std.Usize)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hSafe : MatmulSafe a b rows inner cols)
    (hkk : kk.val ≤ k_end.val)
    (hke : k_end.val ≤ inner.val)
    (hjj : jj.val ≤ j_end.val)
    (hje : j_end.val ≤ cols.val)
    (hie : i_end.val ≤ rows.val)
    (hclen : c.length = rows.val * cols.val)
    (i_start : Std.Usize)
    (his : i_start.val ≤ i_end.val)
    (hcInit : ∀ iRow : Nat, i_start.val ≤ iRow → iRow < i_end.val →
      ∀ j : Nat, jj.val ≤ j → j < j_end.val →
        c.v[iRow * cols.val + j]!.val =
          dotPrefix a b inner.val cols.val iRow j kk.val) :
    ∃ out : alloc.vec.Vec Std.I32,
      matmul_blocked.matmul_loop0_loop0_loop0_loop0
          a b inner cols c i_end kk k_end jj j_end i_start = ok out ∧
      out.length = c.length ∧
      (∀ iRow : Nat, i_start.val ≤ iRow → iRow < i_end.val →
        ∀ j : Nat, jj.val ≤ j → j < j_end.val →
          out.v[iRow * cols.val + j]!.val =
            dotPrefix a b inner.val cols.val iRow j k_end.val) ∧
      (∀ idx : Nat, idx < c.length →
        (∀ iRow : Nat, i_start.val ≤ iRow → iRow < i_end.val →
          ¬(iRow * cols.val + jj.val ≤ idx ∧ idx < iRow * cols.val + j_end.val)) →
        out.v[idx]! = c.v[idx]!) := by
  obtain ⟨out, hOk, hLen, hFill, hRest⟩ := WP.spec_imp_exists
    (matmul_blocked_i_loop_spec a b rows inner cols c i_end kk k_end jj j_end
      hShape hSafe hkk hke hjj hje hie hclen i_start his hcInit)
  exact ⟨out, hOk, hLen, hFill, hRest⟩

/-- Blocked jj-loop: iterates jj in block steps. After completion, all cells
    [iRow*cols + jj_start, iRow*cols + cols) for iRow ∈ [ii, i_end) advance
    from dotPrefix(...kk) to dotPrefix(...k_end). -/
theorem matmul_blocked_jj_loop_spec
    (a b : Slice Std.I32) (rows inner cols : Std.Usize)
    (c : alloc.vec.Vec Std.I32)
    (ii i_end kk k_end : Std.Usize)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hControl : MatmulBlockedControlOk rows inner cols)
    (hSafe : MatmulSafe a b rows inner cols)
    (hii : ii.val ≤ i_end.val)
    (hie : i_end.val ≤ rows.val)
    (hkk : kk.val ≤ k_end.val)
    (hke : k_end.val ≤ inner.val)
    (hclen : c.length = rows.val * cols.val)
    (jj_start : Std.Usize)
    (hjjs : jj_start.val ≤ cols.val)
    (hcInit : ∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
      ∀ j : Nat, jj_start.val ≤ j → j < cols.val →
        c.v[iRow * cols.val + j]!.val =
          dotPrefix a b inner.val cols.val iRow j kk.val) :
    matmul_blocked.matmul_loop0_loop0_loop0
        a b inner cols c ii i_end kk k_end jj_start ⦃ out =>
      out.length = c.length ∧
      (∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
        ∀ j : Nat, jj_start.val ≤ j → j < cols.val →
          out.v[iRow * cols.val + j]!.val =
            dotPrefix a b inner.val cols.val iRow j k_end.val) ∧
      (∀ idx : Nat, idx < c.length →
        (∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
          ¬(iRow * cols.val + jj_start.val ≤ idx ∧
            idx < iRow * cols.val + cols.val)) →
        out.v[idx]! = c.v[idx]!) ⦄ := by
  obtain ⟨_, _, hcolsBlock⟩ : rows.val + 256 ≤ Usize.max ∧ inner.val + 256 ≤ Usize.max ∧
                              cols.val + 256 ≤ Usize.max := hControl
  unfold matmul_blocked.matmul_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => cols.val + 256 - x.2.val)
    (inv := fun ⟨cAcc, jj⟩ =>
      cAcc.length = c.length ∧
      jj_start.val ≤ jj.val ∧ jj.val ≤ cols.val + 256 ∧
      (∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
        ∀ j : Nat, jj_start.val ≤ j → j < min jj.val cols.val →
          cAcc.v[iRow * cols.val + j]!.val =
            dotPrefix a b inner.val cols.val iRow j k_end.val) ∧
      (∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
        ∀ j : Nat, min jj.val cols.val ≤ j → j < cols.val →
          cAcc.v[iRow * cols.val + j]!.val =
            dotPrefix a b inner.val cols.val iRow j kk.val) ∧
      (∀ idx : Nat, idx < c.length →
        (∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
          ¬(iRow * cols.val + jj_start.val ≤ idx ∧
            idx < iRow * cols.val + cols.val)) →
        cAcc.v[idx]! = c.v[idx]!))
  · intro ⟨cAcc, jj⟩ ⟨hclen', hjjs', hjjLe, hFilled, hUnfilled, hRest⟩
    unfold matmul_blocked.matmul_loop0_loop0_loop0.body
    by_cases hjj : jj < cols
    · simp only [hjj, ↓reduceIte]
      have hjjLt : jj.val < cols.val := by scalar_tac
      have hjjBlock : jj.val + 256 ≤ Usize.max := by
        have : jj.val + 256 ≤ cols.val + 256 := by omega
        omega
      step
      unfold matmul_blocked.min_usize
      by_cases hmin : i < cols
      · simp only [hmin, ↓reduceIte, bind_tc_ok]
        -- j_end = jj + 256 (since jj+256 < cols)
        have hjEndVal : i.val = jj.val + 256 := i_post
        have hjEndLtCols : i.val < cols.val := by scalar_tac
        have hjEndLeCols : i.val ≤ cols.val := le_of_lt hjEndLtCols
        have hjjLeI : jj.val ≤ i.val := by omega
        have hjEndCorrect : i.val = min (jj.val + 256) cols.val := by omega
        -- Apply i-loop
        have hcAccInitForI : ∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
            ∀ j : Nat, jj.val ≤ j → j < i.val →
              cAcc.v[iRow * cols.val + j]!.val =
                dotPrefix a b inner.val cols.val iRow j kk.val := by
          intro iRow hiRowLo hiRowHi j hjlo hjhi
          have hjmin : min jj.val cols.val ≤ j := by omega
          have hjcols : j < cols.val := by omega
          exact hUnfilled iRow hiRowLo hiRowHi j hjmin hjcols
        have hclenAcc : cAcc.length = rows.val * cols.val := by rw [hclen']; exact hclen
        obtain ⟨cAcc1, hOk1, hLen1, hFill1, hRest1⟩ :=
          matmul_blocked_i_loop_eq a b rows inner cols cAcc i_end kk k_end jj i
            hShape hSafe hkk hke hjjLeI hjEndLeCols hie hclenAcc ii hii
            hcAccInitForI
        rw [hOk1]
        step
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hLen1]; exact hclen'
        · scalar_tac
        · scalar_tac
        · -- filled: [jj_start, min(jj+256, cols))
          intro iRow hiRowLo hiRowHi j hjlo hjhi
          have hjj1 : jj.val + 256 = jj.val + 256 := rfl
          -- jj1.val = jj.val + 256
          -- min jj1.val cols.val = min (jj.val+256) cols.val = i.val
          by_cases hj_in_block : jj.val ≤ j ∧ j < i.val
          · obtain ⟨hjlo', hjhi'⟩ := hj_in_block
            -- cell touched by i-loop
            exact hFill1 iRow hiRowLo hiRowHi j hjlo' hjhi'
          · push_neg at hj_in_block
            -- j < jj.val (since j < min(jj+256, cols) ≤ jj+256 and not in block means j < jj or j ≥ i.val)
            -- if j ≥ i.val: contradiction with hjhi (j < min jj1 cols ≤ i.val)
            have hjLt : j < jj.val := by
              by_cases hjle : jj.val ≤ j
              · have hji := hj_in_block hjle
                -- j ≥ i.val. But j < min(jj1.val, cols.val). c1.val = jj+256 = i.val.
                -- So min c1.val cols.val ≤ i.val (since i.val ≤ cols.val and i.val = c1.val)
                -- and j < min c1.val cols.val ≤ i.val, contradiction with hji
                have hc1Eq : c1.val = i.val := by scalar_tac
                have : j < min c1.val cols.val := hjhi
                rw [hc1Eq] at this
                have hi_le_cols : i.val ≤ cols.val := hjEndLeCols
                omega
              · omega
            have hjFilledOld := hFilled iRow hiRowLo hiRowHi j hjlo
              (by omega)
            -- cAcc1 unchanged at iRow*cols+j (since iRow row processed but only [jj, i) in row)
            have hidxAcc : iRow * cols.val + j < cAcc.length := by
              rw [hclen', hclen]
              have h1 : (iRow + 1) * cols.val ≤ rows.val * cols.val :=
                Nat.mul_le_mul_right _ (by omega)
              have h2 : (iRow + 1) * cols.val = iRow * cols.val + cols.val := by ring
              have : j < cols.val := by omega
              omega
            have hRest1Arg : ∀ iRow' : Nat, ii.val ≤ iRow' → iRow' < i_end.val →
                ¬(iRow' * cols.val + jj.val ≤ iRow * cols.val + j ∧
                  iRow * cols.val + j < iRow' * cols.val + i.val) := by
              intro iRow' hiRow'Lo hiRow'Hi ⟨h1, h2⟩
              by_cases heq : iRow' = iRow
              · subst heq; omega
              · -- iRow' ≠ iRow; one row's bound conflicts with the other
                by_cases hlt : iRow' < iRow
                · -- iRow' < iRow: iRow'*cols + cols ≤ iRow*cols
                  have h3 : (iRow' + 1) * cols.val ≤ iRow * cols.val :=
                    Nat.mul_le_mul_right _ (by omega)
                  have h4 : (iRow' + 1) * cols.val = iRow' * cols.val + cols.val := by ring
                  have hi_le_cols : i.val ≤ cols.val := hjEndLeCols
                  omega
                · have hgt : iRow < iRow' := by omega
                  have h3 : (iRow + 1) * cols.val ≤ iRow' * cols.val :=
                    Nat.mul_le_mul_right _ (by omega)
                  have h4 : (iRow + 1) * cols.val = iRow * cols.val + cols.val := by ring
                  omega
            have hRest1At := hRest1 (iRow * cols.val + j) hidxAcc hRest1Arg
            rw [hRest1At]; exact hjFilledOld
        · -- unfilled: [min(jj+256, cols), cols)
          intro iRow hiRowLo hiRowHi j hjlo hjhi
          have hjj1Val : jj.val + 256 = (jj.val + 256) := rfl
          -- min jj1.val cols.val = i.val (if jj1 < cols, but jj1 may exceed cols)
          -- actually after iter: jj.val + 256. If jj+256 < cols, min = jj+256 = i. else min = cols.
          -- but we're in by_cases hmin : i < cols, so i = jj+256 < cols, so min jj1 cols = jj+256 = i
          -- (Actually only when jj1 = jj+256 < cols. We are.)
          have : j ≥ i.val := by
            have h1 : (jj.val + 256 : Nat) = i.val := by scalar_tac
            have h2 : min (jj.val + 256) cols.val = i.val := by
              omega
            omega
          have hjOldUn := hUnfilled iRow hiRowLo hiRowHi j
            (by omega)
            hjhi
          have hidxAcc : iRow * cols.val + j < cAcc.length := by
            rw [hclen', hclen]
            have h1 : (iRow + 1) * cols.val ≤ rows.val * cols.val :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : (iRow + 1) * cols.val = iRow * cols.val + cols.val := by ring
            omega
          have hRest1Arg : ∀ iRow' : Nat, ii.val ≤ iRow' → iRow' < i_end.val →
              ¬(iRow' * cols.val + jj.val ≤ iRow * cols.val + j ∧
                iRow * cols.val + j < iRow' * cols.val + i.val) := by
            intro iRow' hiRow'Lo hiRow'Hi ⟨h1, h2⟩
            by_cases heq : iRow' = iRow
            · subst heq; omega
            · by_cases hlt : iRow' < iRow
              · have h3 : (iRow' + 1) * cols.val ≤ iRow * cols.val :=
                  Nat.mul_le_mul_right _ (by omega)
                have h4 : (iRow' + 1) * cols.val = iRow' * cols.val + cols.val := by ring
                have : i.val ≤ cols.val := hjEndLeCols
                omega
              · have hgt : iRow < iRow' := by omega
                have h3 : (iRow + 1) * cols.val ≤ iRow' * cols.val :=
                  Nat.mul_le_mul_right _ (by omega)
                have h4 : (iRow + 1) * cols.val = iRow * cols.val + cols.val := by ring
                omega
          have hRest1At := hRest1 (iRow * cols.val + j) hidxAcc hRest1Arg
          rw [hRest1At]; exact hjOldUn
        · -- rest unchanged
          intro idx hidx hnotIn
          have hRestApp := hRest idx hidx hnotIn
          have hidxAcc : idx < cAcc.length := by rw [hclen']; exact hidx
          have hRest1Arg : ∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
              ¬(iRow * cols.val + jj.val ≤ idx ∧ idx < iRow * cols.val + i.val) := by
            intro iRow hiRowLo hiRowHi ⟨h1, h2⟩
            apply hnotIn iRow hiRowLo hiRowHi
            refine ⟨?_, ?_⟩
            · omega
            · have : i.val ≤ cols.val := hjEndLeCols
              omega
          have hRest1At := hRest1 idx hidxAcc hRest1Arg
          rw [hRest1At]; exact hRestApp
        · scalar_tac
      · simp only [hmin, ↓reduceIte, bind_tc_ok]
        -- j_end = cols (since jj+256 ≥ cols)
        have hjEndVal : i.val = jj.val + 256 := i_post
        have hjj256Cols : cols.val ≤ jj.val + 256 := by scalar_tac
        have hcAccInitForI : ∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
            ∀ j : Nat, jj.val ≤ j → j < cols.val →
              cAcc.v[iRow * cols.val + j]!.val =
                dotPrefix a b inner.val cols.val iRow j kk.val := by
          intro iRow hiRowLo hiRowHi j hjlo hjhi
          have hjmin : min jj.val cols.val ≤ j := by omega
          exact hUnfilled iRow hiRowLo hiRowHi j hjmin hjhi
        have hclenAcc : cAcc.length = rows.val * cols.val := by rw [hclen']; exact hclen
        obtain ⟨cAcc1, hOk1, hLen1, hFill1, hRest1⟩ :=
          matmul_blocked_i_loop_eq a b rows inner cols cAcc i_end kk k_end jj cols
            hShape hSafe hkk hke (le_of_lt hjjLt) (le_refl _) hie hclenAcc ii hii
            hcAccInitForI
        rw [hOk1]
        step
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hLen1]; exact hclen'
        · scalar_tac
        · scalar_tac
        · -- filled: jj1.val + 256 ≥ cols, so min = cols
          intro iRow hiRowLo hiRowHi j hjlo hjhi
          have hmin1 : min (jj.val + 256) cols.val = cols.val := by omega
          have hjlt : j < cols.val := by omega
          by_cases hj_in_block : jj.val ≤ j
          · exact hFill1 iRow hiRowLo hiRowHi j hj_in_block hjlt
          · push_neg at hj_in_block
            -- j < jj.val
            have hjFilledOld := hFilled iRow hiRowLo hiRowHi j hjlo (by omega)
            have hidxAcc : iRow * cols.val + j < cAcc.length := by
              rw [hclen', hclen]
              have h1 : (iRow + 1) * cols.val ≤ rows.val * cols.val :=
                Nat.mul_le_mul_right _ (by omega)
              have h2 : (iRow + 1) * cols.val = iRow * cols.val + cols.val := by ring
              omega
            have hRest1Arg : ∀ iRow' : Nat, ii.val ≤ iRow' → iRow' < i_end.val →
                ¬(iRow' * cols.val + jj.val ≤ iRow * cols.val + j ∧
                  iRow * cols.val + j < iRow' * cols.val + cols.val) := by
              intro iRow' hiRow'Lo hiRow'Hi ⟨h1, h2⟩
              by_cases heq : iRow' = iRow
              · subst heq; omega
              · by_cases hlt : iRow' < iRow
                · have h3 : (iRow' + 1) * cols.val ≤ iRow * cols.val :=
                    Nat.mul_le_mul_right _ (by omega)
                  have h4 : (iRow' + 1) * cols.val = iRow' * cols.val + cols.val := by ring
                  omega
                · have hgt : iRow < iRow' := by omega
                  have h3 : (iRow + 1) * cols.val ≤ iRow' * cols.val :=
                    Nat.mul_le_mul_right _ (by omega)
                  have h4 : (iRow + 1) * cols.val = iRow * cols.val + cols.val := by ring
                  omega
            have hRest1At := hRest1 (iRow * cols.val + j) hidxAcc hRest1Arg
            rw [hRest1At]; exact hjFilledOld
        · -- unfilled: [min(jj+256, cols), cols) is empty when jj+256 ≥ cols
          intro iRow hiRowLo hiRowHi j hjlo hjhi
          have hmin1 : min (jj.val + 256) cols.val = cols.val := by omega
          omega
        · -- rest unchanged
          intro idx hidx hnotIn
          have hRestApp := hRest idx hidx hnotIn
          have hidxAcc : idx < cAcc.length := by rw [hclen']; exact hidx
          have hRest1Arg : ∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
              ¬(iRow * cols.val + jj.val ≤ idx ∧ idx < iRow * cols.val + cols.val) := by
            intro iRow hiRowLo hiRowHi ⟨h1, h2⟩
            apply hnotIn iRow hiRowLo hiRowHi
            refine ⟨?_, h2⟩
            omega
          have hRest1At := hRest1 idx hidxAcc hRest1Arg
          rw [hRest1At]; exact hRestApp
        · scalar_tac
    · simp only [hjj, ↓reduceIte, WP.spec_ok]
      have hjjGe : cols.val ≤ jj.val := by scalar_tac
      refine ⟨hclen', ?_, hRest⟩
      intro iRow hiRowLo hiRowHi j hjlo hjhi
      have : j < min jj.val cols.val := by omega
      exact hFilled iRow hiRowLo hiRowHi j hjlo this
  · refine ⟨rfl, le_refl _, ?_, ?_, ?_, ?_⟩
    · scalar_tac
    · intro iRow hiRowLo hiRowHi j hjlo hjhi
      have : j < jj_start.val := by omega
      omega
    · intro iRow hiRowLo hiRowHi j hjlo hjhi
      have : jj_start.val ≤ j := by
        have : min jj_start.val cols.val ≤ j := hjlo
        omega
      exact hcInit iRow hiRowLo hiRowHi j this hjhi
    · intro idx hidx hnotIn
      rfl

theorem matmul_blocked_jj_loop_eq
    (a b : Slice Std.I32) (rows inner cols : Std.Usize)
    (c : alloc.vec.Vec Std.I32)
    (ii i_end kk k_end : Std.Usize)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hControl : MatmulBlockedControlOk rows inner cols)
    (hSafe : MatmulSafe a b rows inner cols)
    (hii : ii.val ≤ i_end.val)
    (hie : i_end.val ≤ rows.val)
    (hkk : kk.val ≤ k_end.val)
    (hke : k_end.val ≤ inner.val)
    (hclen : c.length = rows.val * cols.val)
    (jj_start : Std.Usize)
    (hjjs : jj_start.val ≤ cols.val)
    (hcInit : ∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
      ∀ j : Nat, jj_start.val ≤ j → j < cols.val →
        c.v[iRow * cols.val + j]!.val =
          dotPrefix a b inner.val cols.val iRow j kk.val) :
    ∃ out : alloc.vec.Vec Std.I32,
      matmul_blocked.matmul_loop0_loop0_loop0
        a b inner cols c ii i_end kk k_end jj_start = ok out ∧
      out.length = c.length ∧
      (∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
        ∀ j : Nat, jj_start.val ≤ j → j < cols.val →
          out.v[iRow * cols.val + j]!.val =
            dotPrefix a b inner.val cols.val iRow j k_end.val) ∧
      (∀ idx : Nat, idx < c.length →
        (∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
          ¬(iRow * cols.val + jj_start.val ≤ idx ∧
            idx < iRow * cols.val + cols.val)) →
        out.v[idx]! = c.v[idx]!) := by
  obtain ⟨out, hOk, hLen, hFill, hRest⟩ := WP.spec_imp_exists
    (matmul_blocked_jj_loop_spec a b rows inner cols c ii i_end kk k_end
      hShape hControl hSafe hii hie hkk hke hclen jj_start hjjs hcInit)
  exact ⟨out, hOk, hLen, hFill, hRest⟩

/-- Blocked kk-loop. Iterates kk in block steps. After completion,
    cells advance from dotPrefix(...kk_start) to dotPrefix(...inner). -/
theorem matmul_blocked_kk_loop_spec
    (a b : Slice Std.I32) (rows inner cols : Std.Usize)
    (c : alloc.vec.Vec Std.I32)
    (ii i_end : Std.Usize)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hControl : MatmulBlockedControlOk rows inner cols)
    (hSafe : MatmulSafe a b rows inner cols)
    (hii : ii.val ≤ i_end.val)
    (hie : i_end.val ≤ rows.val)
    (hclen : c.length = rows.val * cols.val)
    (kk_start : Std.Usize)
    (hkks : kk_start.val ≤ inner.val)
    (hcInit : ∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
      ∀ j : Nat, j < cols.val →
        c.v[iRow * cols.val + j]!.val =
          dotPrefix a b inner.val cols.val iRow j kk_start.val) :
    matmul_blocked.matmul_loop0_loop0 a b inner cols c ii i_end kk_start ⦃ out =>
      out.length = c.length ∧
      (∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
        ∀ j : Nat, j < cols.val →
          out.v[iRow * cols.val + j]!.val =
            dotPrefix a b inner.val cols.val iRow j inner.val) ∧
      (∀ idx : Nat, idx < c.length →
        (∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
          ¬(iRow * cols.val ≤ idx ∧ idx < iRow * cols.val + cols.val)) →
        out.v[idx]! = c.v[idx]!) ⦄ := by
  have hControlCopy := hControl
  obtain ⟨_, hinnerBlock, _⟩ : rows.val + 256 ≤ Usize.max ∧ inner.val + 256 ≤ Usize.max ∧
                              cols.val + 256 ≤ Usize.max := hControlCopy
  unfold matmul_blocked.matmul_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => inner.val + 256 - x.2.val)
    (inv := fun ⟨cAcc, kk⟩ =>
      cAcc.length = c.length ∧
      kk_start.val ≤ kk.val ∧ kk.val ≤ inner.val + 256 ∧
      (∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
        ∀ j : Nat, j < cols.val →
          cAcc.v[iRow * cols.val + j]!.val =
            dotPrefix a b inner.val cols.val iRow j (min kk.val inner.val)) ∧
      (∀ idx : Nat, idx < c.length →
        (∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
          ¬(iRow * cols.val ≤ idx ∧ idx < iRow * cols.val + cols.val)) →
        cAcc.v[idx]! = c.v[idx]!))
  · intro ⟨cAcc, kk⟩ ⟨hclen', hkks', hkkLe, hFilled, hRest⟩
    unfold matmul_blocked.matmul_loop0_loop0.body
    by_cases hkk : kk < inner
    · simp only [hkk, ↓reduceIte]
      have hkkLt : kk.val < inner.val := by scalar_tac
      have hkkBlock : kk.val + 256 ≤ Usize.max := by omega
      step
      unfold matmul_blocked.min_usize
      by_cases hmin : i < inner
      · simp only [hmin, ↓reduceIte, bind_tc_ok]
        have hkEndVal : i.val = kk.val + 256 := i_post
        have hkEndLtInner : i.val < inner.val := by scalar_tac
        have hkEndLeInner : i.val ≤ inner.val := le_of_lt hkEndLtInner
        have hkkLeI : kk.val ≤ i.val := by omega
        have hcAccInitForJJ : ∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
            ∀ j : Nat, (0#usize).val ≤ j → j < cols.val →
              cAcc.v[iRow * cols.val + j]!.val =
                dotPrefix a b inner.val cols.val iRow j kk.val := by
          intro iRow hiRowLo hiRowHi j _ hjcols
          have := hFilled iRow hiRowLo hiRowHi j hjcols
          have hminEq : min kk.val inner.val = kk.val := by omega
          rw [hminEq] at this
          exact this
        have hclenAcc : cAcc.length = rows.val * cols.val := by rw [hclen']; exact hclen
        obtain ⟨cAcc1, hOk1, hLen1, hFill1, hRest1⟩ :=
          matmul_blocked_jj_loop_eq a b rows inner cols cAcc ii i_end kk i
            hShape hControl hSafe hii hie hkkLeI hkEndLeInner hclenAcc 0#usize
            (by scalar_tac) hcAccInitForJJ
        rw [hOk1]
        step as ⟨kk1Var, kk1Var_post⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hLen1]; exact hclen'
        · scalar_tac
        · scalar_tac
        · -- filled
          intro iRow hiRowLo hiRowHi j hjcols
          have hkk1Val : kk1Var.val = kk.val + 256 := kk1Var_post
          have hminEq : min kk1Var.val inner.val = i.val := by
            rw [hkk1Val, ← hkEndVal]
            omega
          rw [hminEq]
          have hjFill := hFill1 iRow hiRowLo hiRowHi j (by simp) hjcols
          exact hjFill
        · -- rest
          intro idx hidx hnotIn
          have hRestApp := hRest idx hidx hnotIn
          have hidxAcc : idx < cAcc.length := by rw [hclen']; exact hidx
          have hRest1Arg : ∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
              ¬(iRow * cols.val + (0#usize).val ≤ idx ∧ idx < iRow * cols.val + cols.val) := by
            intro iRow hiRowLo hiRowHi ⟨h1, h2⟩
            apply hnotIn iRow hiRowLo hiRowHi
            refine ⟨?_, h2⟩
            simpa using h1
          have hRest1At := hRest1 idx hidxAcc hRest1Arg
          rw [hRest1At]; exact hRestApp
        · scalar_tac
      · simp only [hmin, ↓reduceIte, bind_tc_ok]
        have hkEndVal : i.val = kk.val + 256 := i_post
        have hkEndGeInner : inner.val ≤ kk.val + 256 := by scalar_tac
        have hkkLeInner : kk.val ≤ inner.val := le_of_lt hkkLt
        have hcAccInitForJJ : ∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
            ∀ j : Nat, (0#usize).val ≤ j → j < cols.val →
              cAcc.v[iRow * cols.val + j]!.val =
                dotPrefix a b inner.val cols.val iRow j kk.val := by
          intro iRow hiRowLo hiRowHi j _ hjcols
          have := hFilled iRow hiRowLo hiRowHi j hjcols
          have hminEq : min kk.val inner.val = kk.val := by omega
          rw [hminEq] at this
          exact this
        have hclenAcc : cAcc.length = rows.val * cols.val := by rw [hclen']; exact hclen
        obtain ⟨cAcc1, hOk1, hLen1, hFill1, hRest1⟩ :=
          matmul_blocked_jj_loop_eq a b rows inner cols cAcc ii i_end kk inner
            hShape hControl hSafe hii hie hkkLeInner (le_refl _) hclenAcc 0#usize
            (by scalar_tac) hcAccInitForJJ
        rw [hOk1]
        step as ⟨kk1Var, kk1Var_post⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hLen1]; exact hclen'
        · scalar_tac
        · scalar_tac
        · -- filled
          intro iRow hiRowLo hiRowHi j hjcols
          have hkk1Val : kk1Var.val = kk.val + 256 := kk1Var_post
          have hminEq : min kk1Var.val inner.val = inner.val := by
            rw [hkk1Val]
            omega
          rw [hminEq]
          exact hFill1 iRow hiRowLo hiRowHi j (by simp) hjcols
        · -- rest
          intro idx hidx hnotIn
          have hRestApp := hRest idx hidx hnotIn
          have hidxAcc : idx < cAcc.length := by rw [hclen']; exact hidx
          have hRest1Arg : ∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
              ¬(iRow * cols.val + (0#usize).val ≤ idx ∧ idx < iRow * cols.val + cols.val) := by
            intro iRow hiRowLo hiRowHi ⟨h1, h2⟩
            apply hnotIn iRow hiRowLo hiRowHi
            refine ⟨?_, h2⟩
            simpa using h1
          have hRest1At := hRest1 idx hidxAcc hRest1Arg
          rw [hRest1At]; exact hRestApp
        · scalar_tac
    · simp only [hkk, ↓reduceIte, WP.spec_ok]
      have hkkGe : inner.val ≤ kk.val := by scalar_tac
      refine ⟨hclen', ?_, hRest⟩
      intro iRow hiRowLo hiRowHi j hjcols
      have hminEq : min kk.val inner.val = inner.val := by omega
      have := hFilled iRow hiRowLo hiRowHi j hjcols
      rw [hminEq] at this
      exact this
  · refine ⟨rfl, le_refl _, ?_, ?_, ?_⟩
    · scalar_tac
    · intro iRow hiRowLo hiRowHi j hjcols
      have hminEq : min kk_start.val inner.val = kk_start.val := by omega
      rw [hminEq]
      exact hcInit iRow hiRowLo hiRowHi j hjcols
    · intro idx hidx hnotIn
      rfl

theorem matmul_blocked_kk_loop_eq
    (a b : Slice Std.I32) (rows inner cols : Std.Usize)
    (c : alloc.vec.Vec Std.I32)
    (ii i_end : Std.Usize)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hControl : MatmulBlockedControlOk rows inner cols)
    (hSafe : MatmulSafe a b rows inner cols)
    (hii : ii.val ≤ i_end.val)
    (hie : i_end.val ≤ rows.val)
    (hclen : c.length = rows.val * cols.val)
    (kk_start : Std.Usize)
    (hkks : kk_start.val ≤ inner.val)
    (hcInit : ∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
      ∀ j : Nat, j < cols.val →
        c.v[iRow * cols.val + j]!.val =
          dotPrefix a b inner.val cols.val iRow j kk_start.val) :
    ∃ out : alloc.vec.Vec Std.I32,
      matmul_blocked.matmul_loop0_loop0 a b inner cols c ii i_end kk_start = ok out ∧
      out.length = c.length ∧
      (∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
        ∀ j : Nat, j < cols.val →
          out.v[iRow * cols.val + j]!.val =
            dotPrefix a b inner.val cols.val iRow j inner.val) ∧
      (∀ idx : Nat, idx < c.length →
        (∀ iRow : Nat, ii.val ≤ iRow → iRow < i_end.val →
          ¬(iRow * cols.val ≤ idx ∧ idx < iRow * cols.val + cols.val)) →
        out.v[idx]! = c.v[idx]!) := by
  obtain ⟨out, hOk, hLen, hFill, hRest⟩ := WP.spec_imp_exists
    (matmul_blocked_kk_loop_spec a b rows inner cols c ii i_end
      hShape hControl hSafe hii hie hclen kk_start hkks hcInit)
  exact ⟨out, hOk, hLen, hFill, hRest⟩

/-- Outermost ii-loop. After completion, all rows ∈ [ii_start, rows) have
    cells set to dotPrefix(...inner). -/
theorem matmul_blocked_ii_loop_spec
    (a b : Slice Std.I32) (rows inner cols : Std.Usize)
    (c : alloc.vec.Vec Std.I32)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hControl : MatmulBlockedControlOk rows inner cols)
    (hSafe : MatmulSafe a b rows inner cols)
    (hclen : c.length = rows.val * cols.val)
    (ii_start : Std.Usize)
    (hiis : ii_start.val ≤ rows.val)
    (hcInit : ∀ iRow : Nat, ii_start.val ≤ iRow → iRow < rows.val →
      ∀ j : Nat, j < cols.val →
        c.v[iRow * cols.val + j]!.val = 0) :
    matmul_blocked.matmul_loop0 a b rows inner cols c ii_start ⦃ out =>
      out.length = c.length ∧
      (∀ iRow : Nat, ii_start.val ≤ iRow → iRow < rows.val →
        ∀ j : Nat, j < cols.val →
          out.v[iRow * cols.val + j]!.val =
            dotPrefix a b inner.val cols.val iRow j inner.val) ∧
      (∀ idx : Nat, idx < c.length →
        (∀ iRow : Nat, ii_start.val ≤ iRow → iRow < rows.val →
          ¬(iRow * cols.val ≤ idx ∧ idx < iRow * cols.val + cols.val)) →
        out.v[idx]! = c.v[idx]!) ⦄ := by
  have hControlCopy := hControl
  obtain ⟨hrowsBlock, _, _⟩ : rows.val + 256 ≤ Usize.max ∧ inner.val + 256 ≤ Usize.max ∧
                              cols.val + 256 ≤ Usize.max := hControlCopy
  unfold matmul_blocked.matmul_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.I32 × Std.Usize) => rows.val + 256 - x.2.val)
    (inv := fun ⟨cAcc, ii⟩ =>
      cAcc.length = c.length ∧
      ii_start.val ≤ ii.val ∧ ii.val ≤ rows.val + 256 ∧
      (∀ iRow : Nat, ii_start.val ≤ iRow → iRow < min ii.val rows.val →
        ∀ j : Nat, j < cols.val →
          cAcc.v[iRow * cols.val + j]!.val =
            dotPrefix a b inner.val cols.val iRow j inner.val) ∧
      (∀ iRow : Nat, min ii.val rows.val ≤ iRow → iRow < rows.val →
        ∀ j : Nat, j < cols.val →
          cAcc.v[iRow * cols.val + j]!.val = 0) ∧
      (∀ idx : Nat, idx < c.length →
        (∀ iRow : Nat, ii_start.val ≤ iRow → iRow < rows.val →
          ¬(iRow * cols.val ≤ idx ∧ idx < iRow * cols.val + cols.val)) →
        cAcc.v[idx]! = c.v[idx]!))
  · intro ⟨cAcc, ii⟩ ⟨hclen', hiis', hiiLe, hFilled, hUnfilled, hRest⟩
    unfold matmul_blocked.matmul_loop0.body
    by_cases hii : ii < rows
    · simp only [hii, ↓reduceIte]
      have hiiLt : ii.val < rows.val := by scalar_tac
      have hiiBlock : ii.val + 256 ≤ Usize.max := by omega
      step
      unfold matmul_blocked.min_usize
      by_cases hmin : i < rows
      · simp only [hmin, ↓reduceIte, bind_tc_ok]
        have hiEndVal : i.val = ii.val + 256 := i_post
        have hiEndLtRows : i.val < rows.val := by scalar_tac
        have hiEndLeRows : i.val ≤ rows.val := le_of_lt hiEndLtRows
        have hiiLeI : ii.val ≤ i.val := by omega
        have hcAccInitForKK : ∀ iRow : Nat, ii.val ≤ iRow → iRow < i.val →
            ∀ j : Nat, j < cols.val →
              cAcc.v[iRow * cols.val + j]!.val =
                dotPrefix a b inner.val cols.val iRow j (0#usize).val := by
          intro iRow hiRowLo hiRowHi j hjcols
          have hminCur : min ii.val rows.val ≤ iRow := by omega
          have hiRowRows : iRow < rows.val := by omega
          have := hUnfilled iRow hminCur hiRowRows j hjcols
          simp [dotPrefix]
          convert this using 2
          simp [List.getElem!_eq_getElem?_getD]
        have hclenAcc : cAcc.length = rows.val * cols.val := by rw [hclen']; exact hclen
        obtain ⟨cAcc1, hOk1, hLen1, hFill1, hRest1⟩ :=
          matmul_blocked_kk_loop_eq a b rows inner cols cAcc ii i
            hShape hControl hSafe hiiLeI hiEndLeRows hclenAcc 0#usize
            (by scalar_tac) hcAccInitForKK
        rw [hOk1]
        step as ⟨ii1Var, ii1Var_post⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hLen1]; exact hclen'
        · scalar_tac
        · scalar_tac
        · -- filled for [ii_start, min(ii+256, rows))
          intro iRow hiRowLo hiRowHi j hjcols
          have hii1Val : ii1Var.val = ii.val + 256 := ii1Var_post
          have hminEq : min ii1Var.val rows.val = i.val := by
            rw [hii1Val, ← hiEndVal]; omega
          rw [hminEq] at hiRowHi
          by_cases h_in_block : ii.val ≤ iRow
          · -- iRow in [ii, i.val)
            exact hFill1 iRow h_in_block hiRowHi j hjcols
          · push_neg at h_in_block
            -- iRow < ii, was already filled
            have hiRowOldFill : iRow < min ii.val rows.val := by omega
            have hOldFill := hFilled iRow hiRowLo hiRowOldFill j hjcols
            have hidxAcc : iRow * cols.val + j < cAcc.length := by
              rw [hclen', hclen]
              have h1 : (iRow + 1) * cols.val ≤ rows.val * cols.val :=
                Nat.mul_le_mul_right _ (by omega)
              have h2 : (iRow + 1) * cols.val = iRow * cols.val + cols.val := by ring
              omega
            have hRest1Arg : ∀ iRow' : Nat, ii.val ≤ iRow' → iRow' < i.val →
                ¬(iRow' * cols.val ≤ iRow * cols.val + j ∧
                  iRow * cols.val + j < iRow' * cols.val + cols.val) := by
              intro iRow' hiRow'Lo hiRow'Hi ⟨h1, h2⟩
              have h3 : (iRow + 1) * cols.val ≤ iRow' * cols.val :=
                Nat.mul_le_mul_right _ (by omega)
              have h4 : (iRow + 1) * cols.val = iRow * cols.val + cols.val := by ring
              omega
            have hRest1At := hRest1 (iRow * cols.val + j) hidxAcc hRest1Arg
            rw [hRest1At]; exact hOldFill
        · -- unfilled for [min(ii+256, rows), rows)
          intro iRow hiRowLo hiRowHi j hjcols
          have hii1Val : ii1Var.val = ii.val + 256 := ii1Var_post
          have hminEq : min ii1Var.val rows.val = i.val := by
            rw [hii1Val, ← hiEndVal]; omega
          rw [hminEq] at hiRowLo
          have hOldUn : min ii.val rows.val ≤ iRow := by omega
          have hUnf := hUnfilled iRow hOldUn hiRowHi j hjcols
          have hidxAcc : iRow * cols.val + j < cAcc.length := by
            rw [hclen', hclen]
            have h1 : (iRow + 1) * cols.val ≤ rows.val * cols.val :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : (iRow + 1) * cols.val = iRow * cols.val + cols.val := by ring
            omega
          have hRest1Arg : ∀ iRow' : Nat, ii.val ≤ iRow' → iRow' < i.val →
              ¬(iRow' * cols.val ≤ iRow * cols.val + j ∧
                iRow * cols.val + j < iRow' * cols.val + cols.val) := by
            intro iRow' hiRow'Lo hiRow'Hi ⟨h1, h2⟩
            have h3 : (iRow' + 1) * cols.val ≤ iRow * cols.val :=
              Nat.mul_le_mul_right _ (by omega)
            have h4 : (iRow' + 1) * cols.val = iRow' * cols.val + cols.val := by ring
            omega
          have hRest1At := hRest1 (iRow * cols.val + j) hidxAcc hRest1Arg
          rw [hRest1At]; exact hUnf
        · -- rest
          intro idx hidx hnotIn
          have hRestApp := hRest idx hidx hnotIn
          have hidxAcc : idx < cAcc.length := by rw [hclen']; exact hidx
          have hRest1Arg : ∀ iRow : Nat, ii.val ≤ iRow → iRow < i.val →
              ¬(iRow * cols.val ≤ idx ∧ idx < iRow * cols.val + cols.val) := by
            intro iRow hiRowLo hiRowHi
            apply hnotIn iRow (by omega) (by omega)
          have hRest1At := hRest1 idx hidxAcc hRest1Arg
          rw [hRest1At]; exact hRestApp
        · scalar_tac
      · simp only [hmin, ↓reduceIte, bind_tc_ok]
        have hiEndVal : i.val = ii.val + 256 := i_post
        have hiEndGeRows : rows.val ≤ ii.val + 256 := by scalar_tac
        have hiiLeRows : ii.val ≤ rows.val := le_of_lt hiiLt
        have hcAccInitForKK : ∀ iRow : Nat, ii.val ≤ iRow → iRow < rows.val →
            ∀ j : Nat, j < cols.val →
              cAcc.v[iRow * cols.val + j]!.val =
                dotPrefix a b inner.val cols.val iRow j (0#usize).val := by
          intro iRow hiRowLo hiRowHi j hjcols
          have hminCur : min ii.val rows.val ≤ iRow := by omega
          have := hUnfilled iRow hminCur hiRowHi j hjcols
          simp [dotPrefix]
          convert this using 2
          simp [List.getElem!_eq_getElem?_getD]
        have hclenAcc : cAcc.length = rows.val * cols.val := by rw [hclen']; exact hclen
        obtain ⟨cAcc1, hOk1, hLen1, hFill1, hRest1⟩ :=
          matmul_blocked_kk_loop_eq a b rows inner cols cAcc ii rows
            hShape hControl hSafe hiiLeRows (le_refl _) hclenAcc 0#usize
            (by scalar_tac) hcAccInitForKK
        rw [hOk1]
        step as ⟨ii1Var, ii1Var_post⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hLen1]; exact hclen'
        · scalar_tac
        · scalar_tac
        · intro iRow hiRowLo hiRowHi j hjcols
          have hii1Val : ii1Var.val = ii.val + 256 := ii1Var_post
          have hminEq : min ii1Var.val rows.val = rows.val := by
            rw [hii1Val]; omega
          rw [hminEq] at hiRowHi
          by_cases h_in_block : ii.val ≤ iRow
          · exact hFill1 iRow h_in_block hiRowHi j hjcols
          · push_neg at h_in_block
            have hiRowOldFill : iRow < min ii.val rows.val := by omega
            have hOldFill := hFilled iRow hiRowLo hiRowOldFill j hjcols
            have hidxAcc : iRow * cols.val + j < cAcc.length := by
              rw [hclen', hclen]
              have h1 : (iRow + 1) * cols.val ≤ rows.val * cols.val :=
                Nat.mul_le_mul_right _ (by omega)
              have h2 : (iRow + 1) * cols.val = iRow * cols.val + cols.val := by ring
              omega
            have hRest1Arg : ∀ iRow' : Nat, ii.val ≤ iRow' → iRow' < rows.val →
                ¬(iRow' * cols.val ≤ iRow * cols.val + j ∧
                  iRow * cols.val + j < iRow' * cols.val + cols.val) := by
              intro iRow' hiRow'Lo hiRow'Hi ⟨h1, h2⟩
              have h3 : (iRow + 1) * cols.val ≤ iRow' * cols.val :=
                Nat.mul_le_mul_right _ (by omega)
              have h4 : (iRow + 1) * cols.val = iRow * cols.val + cols.val := by ring
              omega
            have hRest1At := hRest1 (iRow * cols.val + j) hidxAcc hRest1Arg
            rw [hRest1At]; exact hOldFill
        · intro iRow hiRowLo hiRowHi j hjcols
          have hii1Val : ii1Var.val = ii.val + 256 := ii1Var_post
          have hminEq : min ii1Var.val rows.val = rows.val := by
            rw [hii1Val]; omega
          rw [hminEq] at hiRowLo
          omega
        · intro idx hidx hnotIn
          have hRestApp := hRest idx hidx hnotIn
          have hidxAcc : idx < cAcc.length := by rw [hclen']; exact hidx
          have hRest1Arg : ∀ iRow : Nat, ii.val ≤ iRow → iRow < rows.val →
              ¬(iRow * cols.val ≤ idx ∧ idx < iRow * cols.val + cols.val) := by
            intro iRow hiRowLo hiRowHi
            apply hnotIn iRow (by omega) hiRowHi
          have hRest1At := hRest1 idx hidxAcc hRest1Arg
          rw [hRest1At]; exact hRestApp
        · scalar_tac
    · simp only [hii, ↓reduceIte, WP.spec_ok]
      have hiiGe : rows.val ≤ ii.val := by scalar_tac
      refine ⟨hclen', ?_, hRest⟩
      intro iRow hiRowLo hiRowHi j hjcols
      have hminEq : min ii.val rows.val = rows.val := by omega
      have := hFilled iRow hiRowLo (by rw [hminEq]; exact hiRowHi) j hjcols
      exact this
  · refine ⟨rfl, le_refl _, ?_, ?_, ?_, ?_⟩
    · scalar_tac
    · intro iRow hiRowLo hiRowHi j hjcols
      have : iRow < ii_start.val := by
        have : iRow < min ii_start.val rows.val := hiRowHi
        omega
      omega
    · intro iRow hiRowLo hiRowHi j hjcols
      have hii_le : ii_start.val ≤ iRow := by
        have : min ii_start.val rows.val ≤ iRow := hiRowLo
        omega
      have heq := hcInit iRow hii_le hiRowHi j hjcols
      convert heq using 2
    · intro idx hidx hnotIn
      rfl

theorem matmul_blocked_ii_loop_eq
    (a b : Slice Std.I32) (rows inner cols : Std.Usize)
    (c : alloc.vec.Vec Std.I32)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hControl : MatmulBlockedControlOk rows inner cols)
    (hSafe : MatmulSafe a b rows inner cols)
    (hclen : c.length = rows.val * cols.val)
    (ii_start : Std.Usize)
    (hiis : ii_start.val ≤ rows.val)
    (hcInit : ∀ iRow : Nat, ii_start.val ≤ iRow → iRow < rows.val →
      ∀ j : Nat, j < cols.val →
        c.v[iRow * cols.val + j]!.val = 0) :
    ∃ out : alloc.vec.Vec Std.I32,
      matmul_blocked.matmul_loop0 a b rows inner cols c ii_start = ok out ∧
      out.length = c.length ∧
      (∀ iRow : Nat, ii_start.val ≤ iRow → iRow < rows.val →
        ∀ j : Nat, j < cols.val →
          out.v[iRow * cols.val + j]!.val =
            dotPrefix a b inner.val cols.val iRow j inner.val) ∧
      (∀ idx : Nat, idx < c.length →
        (∀ iRow : Nat, ii_start.val ≤ iRow → iRow < rows.val →
          ¬(iRow * cols.val ≤ idx ∧ idx < iRow * cols.val + cols.val)) →
        out.v[idx]! = c.v[idx]!) := by
  obtain ⟨out, hOk, hLen, hFill, hRest⟩ := WP.spec_imp_exists
    (matmul_blocked_ii_loop_spec a b rows inner cols c hShape hControl hSafe
      hclen ii_start hiis hcInit)
  exact ⟨out, hOk, hLen, hFill, hRest⟩

theorem matmul_blocked_matmul_eq
    (a b : Slice Std.I32) (rows inner cols : Std.Usize)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hControl : MatmulBlockedControlOk rows inner cols)
    (hSafe : MatmulSafe a b rows inner cols) :
    ∃ out : alloc.vec.Vec Std.I32,
      matmul_blocked.matmul a b rows inner cols = ok out ∧
      out.length = rows.val * cols.val ∧
      (∀ i' j' : Nat, i' < rows.val → j' < cols.val →
        out.v[i' * cols.val + j']!.val =
          dotPrefix a b inner.val cols.val i' j' inner.val) := by
  unfold matmul_blocked.matmul
  obtain ⟨ha_len, hb_len, hrc⟩ := hShape
  -- rows * cols evaluates to ok ⟨rows.val * cols.val, hrc⟩
  obtain ⟨len, hLenOk, hLenVal⟩ : ∃ len : Std.Usize,
      (rows * cols : Result Std.Usize) = ok len ∧ len.val = rows.val * cols.val := by
    have hMul : (rows * cols : Result Std.Usize) ⦃ out =>
        out.val = rows.val * cols.val ⦄ := by step*
    obtain ⟨len, hOk, hVal⟩ := WP.spec_imp_exists hMul
    exact ⟨len, hOk, hVal⟩
  rw [hLenOk]
  simp only [bind_tc_ok]
  -- Use blocked's zero_matrix here. We use that it's equivalent.
  rw [show (matmul_blocked.zero_matrix len) = matmul_naive.zero_matrix len from
        (zero_matrix_equiv len).symm]
  obtain ⟨cZero, hZeroOk, hcZeroList⟩ : ∃ cZero : alloc.vec.Vec Std.I32,
      matmul_naive.zero_matrix len = ok cZero ∧
      cZero.v = List.replicate len.val 0#i32 := by
    obtain ⟨cZero, hOk, hList⟩ := WP.spec_imp_exists
      (matmul_naive_zero_matrix_zeros len)
    exact ⟨cZero, hOk, hList⟩
  rw [hZeroOk]
  simp only [bind_tc_ok]
  have hcZeroLenFull : cZero.length = rows.val * cols.val := by
    show cZero.v.length = rows.val * cols.val
    rw [hcZeroList, List.length_replicate, hLenVal]
  have hcZeroAllZero : ∀ iRow : Nat, (0#usize).val ≤ iRow → iRow < rows.val →
      ∀ j : Nat, j < cols.val →
        cZero.v[iRow * cols.val + j]!.val = 0 := by
    intro iRow _ hiRowHi j hjcols
    rw [hcZeroList]
    have hidx : iRow * cols.val + j < len.val := by
      rw [hLenVal]
      have h1 : (iRow + 1) * cols.val ≤ rows.val * cols.val :=
        Nat.mul_le_mul_right _ hiRowHi
      have h2 : (iRow + 1) * cols.val = iRow * cols.val + cols.val := by ring
      omega
    simp [hidx]
  obtain ⟨out, hOutOk, hOutLen, hOutFill, _⟩ :=
    matmul_blocked_ii_loop_eq a b rows inner cols cZero ⟨ha_len, hb_len, hrc⟩
      hControl hSafe hcZeroLenFull 0#usize (by scalar_tac) hcZeroAllZero
  refine ⟨out, hOutOk, ?_, ?_⟩
  · rw [hOutLen]; exact hcZeroLenFull
  · intro i' j' hi'lt hj'lt
    exact hOutFill i' (by simp) hi'lt j' hj'lt

theorem matmul_naive_matmul_eq
    (a b : Slice Std.I32) (rows inner cols : Std.Usize)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hSafe : MatmulSafe a b rows inner cols) :
    ∃ out : alloc.vec.Vec Std.I32,
      matmul_naive.matmul a b rows inner cols = ok out ∧
      out.length = rows.val * cols.val ∧
      (∀ i' j' : Nat, i' < rows.val → j' < cols.val →
        out.v[i' * cols.val + j']!.val =
          dotPrefix a b inner.val cols.val i' j' inner.val) := by
  unfold matmul_naive.matmul
  obtain ⟨ha_len, hb_len, hrc⟩ := hShape
  -- rows * cols evaluates to ok ⟨rows.val * cols.val, hrc⟩
  obtain ⟨len, hLenOk, hLenVal⟩ : ∃ len : Std.Usize,
      (rows * cols : Result Std.Usize) = ok len ∧ len.val = rows.val * cols.val := by
    have hMul : (rows * cols : Result Std.Usize) ⦃ out =>
        out.val = rows.val * cols.val ⦄ := by step*
    obtain ⟨len, hOk, hVal⟩ := WP.spec_imp_exists hMul
    exact ⟨len, hOk, hVal⟩
  rw [hLenOk]
  simp only [bind_tc_ok]
  obtain ⟨cZero, hZeroOk, hcZeroLen⟩ : ∃ cZero : alloc.vec.Vec Std.I32,
      matmul_naive.zero_matrix len = ok cZero ∧
      cZero.length = len.val := by
    obtain ⟨cZero, hOk, hLen⟩ := WP.spec_imp_exists
      (matmul_naive_zero_matrix_length len)
    exact ⟨cZero, hOk, hLen⟩
  rw [hZeroOk]
  simp only [bind_tc_ok]
  have hcZeroLenFull : cZero.length = rows.val * cols.val := by
    rw [hcZeroLen, hLenVal]
  obtain ⟨out, hOutOk, hOutLen, hOutFill⟩ :=
    matmul_naive_i_loop_eq a b rows inner cols cZero ⟨ha_len, hb_len, hrc⟩ hSafe
      hcZeroLenFull
  exact ⟨out, hOutOk, by rw [hOutLen]; exact hcZeroLenFull, hOutFill⟩

/-! ## Final equivalence theorem

The naive and blocked Aeneas translations of matrix multiplication produce
identical `Result` values whenever:

* the input shapes match (`MatmulInputsOk`);
* the blocked driver's block-step arithmetic does not overflow
  (`MatmulBlockedControlOk`);
* every intermediate `i32` operation stays in range (`MatmulSafe`).

Under those hypotheses both implementations succeed and return the same
row-major matrix where each cell equals the `dotPrefix` of the corresponding
row/column. -/
theorem matmul_equiv
    (a : Slice Std.I32) (b : Slice Std.I32)
    (rows : Std.Usize) (inner : Std.Usize) (cols : Std.Usize)
    (hShape : MatmulInputsOk a b rows inner cols)
    (hControl : MatmulBlockedControlOk rows inner cols)
    (hSafe : MatmulSafe a b rows inner cols) :
    matmul_naive.matmul a b rows inner cols =
      matmul_blocked.matmul a b rows inner cols := by
  obtain ⟨outN, hOkN, hLenN, hFillN⟩ :=
    matmul_naive_matmul_eq a b rows inner cols hShape hSafe
  obtain ⟨outB, hOkB, hLenB, hFillB⟩ :=
    matmul_blocked_matmul_eq a b rows inner cols hShape hControl hSafe
  rw [hOkN, hOkB]
  congr 1
  -- outN = outB as Vec.  Vec is a Subtype of List, so use Subtype.ext.
  apply Subtype.ext
  apply List.ext_getElem
  · show outN.v.length = outB.v.length
    rw [show outN.v.length = outN.length from rfl, hLenN]
    rw [show outB.v.length = outB.length from rfl, hLenB]
  · intro idx hN hB
    -- Each cell determined by spec; i, j extracted from idx.
    have hN_lt : idx < rows.val * cols.val := by
      rw [show outN.v.length = outN.length from rfl, hLenN] at hN
      exact hN
    -- cols > 0 since idx < rows*cols and idx ≥ 0.
    have hcolsPos : 0 < cols.val := by
      by_contra h
      push_neg at h
      have : cols.val = 0 := by omega
      rw [this] at hN_lt
      omega
    have hi : idx / cols.val < rows.val := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_comm]
      exact hN_lt
    have hj : idx % cols.val < cols.val := Nat.mod_lt _ hcolsPos
    have hidx_eq : idx = (idx / cols.val) * cols.val + (idx % cols.val) := by
      have h1 := Nat.div_add_mod idx cols.val
      have h2 : cols.val * (idx / cols.val) = (idx / cols.val) * cols.val := by ring
      omega
    have hOutNVal := hFillN (idx / cols.val) (idx % cols.val) hi hj
    have hOutBVal := hFillB (idx / cols.val) (idx % cols.val) hi hj
    -- outN.v[idx]!.val = outB.v[idx]!.val
    have hN_idx : idx < outN.v.length := hN
    have hB_idx : idx < outB.v.length := hB
    have hN_eq : outN.v[idx] = outN.v[idx]! := by
      simp [hN_idx]
    have hB_eq : outB.v[idx] = outB.v[idx]! := by
      simp [hB_idx]
    rw [hN_eq, hB_eq]
    apply Std.IScalar.eq_of_val_eq
    rw [show outN.v[idx]! = outN.v[(idx / cols.val) * cols.val + (idx % cols.val)]!
        from by rw [← hidx_eq]]
    rw [show outB.v[idx]! = outB.v[(idx / cols.val) * cols.val + (idx % cols.val)]!
        from by rw [← hidx_eq]]
    rw [hOutNVal, hOutBVal]



