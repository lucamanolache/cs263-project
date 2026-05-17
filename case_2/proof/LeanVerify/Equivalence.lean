import LeanVerify.InsertionSort
import LeanVerify.Quicksort
import Mathlib.Data.List.Sort
import Mathlib.Order.RelClasses

open Aeneas Aeneas.Std Result ControlFlow Error
open List (Perm Pairwise)

set_option maxHeartbeats 16000000

/-! ## Helpers -/

private theorem getElem_bang_eq {α} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) :
    l[i]! = l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih => cases i with
    | zero => rfl
    | succ n => exact ih n (by simp [List.length_cons] at h; omega)

/-- Swapping v[j] and v[j-1] via set is a permutation (adjacent swap). -/
theorem list_swap_down_perm {α : Type*} [Inhabited α] (l : List α) (j : Nat)
    (hj : 0 < j) (hjl : j < l.length) :
    ((l.set j l[j - 1]!).set (j - 1) l[j]!).Perm l := by
  induction l generalizing j with
  | nil => simp at hjl
  | cons a t ih =>
    cases j with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        cases t with
        | nil => simp at hjl
        | cons b t' => simp [List.set]; exact Perm.swap a b t'
      | succ m =>
        have htl : m + 1 < t.length := by simp [List.length_cons] at hjl; omega
        simp only [List.set_cons_succ,
                    List.getElem!_cons_nzero _ _ _ (show Nat.not_eq (m + 1 + 1) 0 from Or.inl (by omega)),
                    Nat.succ_sub_one]
        exact Perm.cons a (ih (m + 1) (by omega) htl)

/-- General swap of positions i and j is a permutation. -/
theorem list_general_swap_perm (l : List Std.U32) (i j : Nat)
    (hi : i < l.length) (hj : j < l.length) :
    ((l.set i l[j]!).set j l[i]!).Perm l := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    if hij : i = j then
      subst hij
      conv_lhs => rw [List.set_getElem!, List.set_getElem!]
    else
      match i, j, hij with
      | 0, j + 1, _ =>
        have hjt : j < t.length := by simp [List.length_cons] at hj; omega
        rw [getElem_bang_eq _ _ hj, getElem_bang_eq _ _ hi]
        simp only [List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero,
                    List.getElem_cons_succ]
        exact ((List.set_perm_cons_eraseIdx hjt a).cons _).trans
              ((Perm.swap a t[j] _).trans
               ((List.getElem_cons_eraseIdx_perm hjt).cons a))
      | i + 1, 0, _ =>
        have hit : i < t.length := by simp [List.length_cons] at hi; omega
        rw [getElem_bang_eq _ _ hj, getElem_bang_eq _ _ hi]
        simp only [List.set_cons_succ, List.set_cons_zero, List.getElem_cons_succ,
                    List.getElem_cons_zero]
        exact ((List.set_perm_cons_eraseIdx hit a).cons _).trans
              ((Perm.swap a t[i] _).trans
               ((List.getElem_cons_eraseIdx_perm hit).cons a))
      | i + 1, j + 1, _ =>
        simp only [List.set_cons_succ,
                    List.getElem!_cons_nzero _ _ _ (show Nat.not_eq (j + 1) 0 from Or.inl (by omega)),
                    List.getElem!_cons_nzero _ _ _ (show Nat.not_eq (i + 1) 0 from Or.inl (by omega))]
        exact (ih i j (by simp [List.length_cons] at hi; omega)
                      (by simp [List.length_cons] at hj; omega)).cons a

/-! ## Inner loop: perm + length -/

@[step]
theorem inner_loop_spec (v : alloc.vec.Vec Std.U32) (j : Std.Usize)
    (hj : j.val < v.length) :
    insertion_sort.sort_loop0_loop0 v j ⦃ v' =>
      v'.v.Perm v.v ∧ v'.length = v.length ⦄ := by
  unfold insertion_sort.sort_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.U32 × Std.Usize) => x.2.val)
    (inv := fun ⟨w, k⟩ => k.val < w.length ∧ w.v.Perm v.v ∧ w.length = v.length)
  · intro ⟨v', j'⟩ ⟨hj', hperm, hlen⟩
    unfold insertion_sort.sort_loop0_loop0.body
    step*
    all_goals (first
      | exact ⟨hperm, hlen⟩
      | scalar_tac
      | (refine ⟨by scalar_tac, ?_, by scalar_tac, by scalar_tac⟩
         apply Perm.trans _ hperm
         simp_all only [alloc.vec.Vec.set, alloc.vec.Vec.v]
         exact list_swap_down_perm _ _ (by omega) (by simp_all [alloc.vec.Vec.length])))
  · exact ⟨hj, Perm.refl _, rfl⟩

/-! ## Outer loop: perm + length -/

@[step]
theorem outer_loop_perm (v : alloc.vec.Vec Std.U32) (i : Std.Usize) :
    insertion_sort.sort_loop0 v i ⦃ v' =>
      v'.v.Perm v.v ∧ v'.length = v.length ⦄ := by
  unfold insertion_sort.sort_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.U32 × Std.Usize) => x.1.length - x.2.val)
    (inv := fun ⟨w, k⟩ => w.v.Perm v.v ∧ w.length = v.length)
  · intro ⟨v', i'⟩ ⟨hperm, hlen⟩
    unfold insertion_sort.sort_loop0.body
    step*
    all_goals (first
      | exact ⟨hperm, hlen⟩
      | scalar_tac
      | (simp_all only [alloc.vec.Vec.v, alloc.vec.Vec.length]
         constructor
         · exact Perm.trans (by assumption) hperm
         · constructor <;> scalar_tac))
  · exact ⟨Perm.refl _, rfl⟩

/-! ## Insertion sort: perm + length -/

theorem insertion_sort_perm (v : alloc.vec.Vec Std.U32) :
    insertion_sort.sort v ⦃ v' =>
      v'.v.Perm v.v ∧ v'.length = v.length ⦄ := by
  unfold insertion_sort.sort
  exact outer_loop_perm v 1#usize

/-! ## Quicksort partition loop: perm + length -/

@[step]
theorem quicksort_partition_loop_perm
    (v : alloc.vec.Vec Std.U32) (high : Std.Usize) (pivot : Std.U32)
    (i j : Std.Usize)
    (hhigh : high.val < v.length) (hi : i.val ≤ j.val) (hj : j.val ≤ high.val) :
    quicksort.partition_loop v high pivot i j ⦃ (v', p) =>
      v'.v.Perm v.v ∧ v'.length = v.length ∧
      i.val ≤ p.val ∧ p.val ≤ high.val ⦄ := by
  unfold quicksort.partition_loop
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.U32 × Std.Usize × Std.Usize) => high.val - x.2.2.val)
    (inv := fun ⟨w, ii, jj⟩ => w.v.Perm v.v ∧ w.length = v.length ∧
            i.val ≤ ii.val ∧ ii.val ≤ jj.val ∧ jj.val ≤ high.val ∧ high.val < w.length)
  · intro ⟨v', ii, jj⟩ ⟨hperm, hlen, hilo, hii, hjj, hhigh'⟩
    unfold quicksort.partition_loop.body
    step*
    all_goals (first
      | scalar_tac
      | omega
      | assumption
      | (simp_all only [alloc.vec.Vec.set, alloc.vec.Vec.v, alloc.vec.Vec.length]
         first
         | (refine ⟨(list_general_swap_perm _ _ _ ?_ ?_).trans ?_, ?_, ?_, ?_, ?_, ?_⟩
            all_goals (first | assumption | scalar_tac | omega))
         | (refine ⟨?_, ?_, ?_, ?_⟩; all_goals (first | assumption | scalar_tac | omega))
         | (constructor
            · exact (list_general_swap_perm _ _ _ (by scalar_tac) (by scalar_tac)).trans hperm
            · constructor <;> [scalar_tac; constructor <;> [scalar_tac; constructor <;> [scalar_tac; scalar_tac]]])
         | (refine ⟨hperm, hlen, ?_, ?_⟩ <;> scalar_tac)
         | (refine ⟨?_, ?_, ?_, ?_⟩ <;> (first | assumption | scalar_tac))))
  · exact ⟨Perm.refl _, rfl, le_refl _, hi, hj, hhigh⟩

@[step]
theorem quicksort_partition_perm
    (v : alloc.vec.Vec Std.U32) (low high : Std.Usize)
    (hlow : low.val ≤ high.val) (hhigh : high.val < v.length) :
    quicksort.partition v low high ⦃ (p, v') =>
      v'.v.Perm v.v ∧ v'.length = v.length ∧
      low.val ≤ p.val ∧ p.val ≤ high.val ⦄ := by
  unfold quicksort.partition
  step*
  all_goals (first
    | scalar_tac
    | (simp_all only [alloc.vec.Vec.set, alloc.vec.Vec.v, alloc.vec.Vec.length]
       refine ⟨(list_general_swap_perm _ _ _ ?_ ?_).trans ?_, ?_, ?_, ?_⟩
       all_goals (first | assumption | scalar_tac))
    | omega)

@[step]
theorem quicksort_range_perm
    (v : alloc.vec.Vec Std.U32) (low high : Std.Usize)
    (hhigh : high.val < v.length) :
    quicksort.quicksort_range v low high ⦃ v' =>
      v'.v.Perm v.v ∧ v'.length = v.length ⦄ := by
  unfold quicksort.quicksort_range
  split
  · simp_all
  · rename_i hlt; push_neg at hlt
    step*
    all_goals (first
      | scalar_tac
      | (obtain ⟨hp1, _, _, _⟩ := ‹_ ∧ _ ∧ _ ∧ _›
         exact ⟨(by assumption : Perm _ _).trans hp1, by scalar_tac⟩)
      | (obtain ⟨hp1, _, _, _⟩ := ‹_ ∧ _ ∧ _ ∧ _›
         exact ⟨(by assumption : Perm _ _).trans ((by assumption : Perm _ _).trans hp1), by scalar_tac⟩))
termination_by high.val - low.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem quicksort_perm (v : alloc.vec.Vec Std.U32) :
    quicksort.sort v ⦃ v' =>
      v'.v.Perm v.v ∧ v'.length = v.length ⦄ := by
  unfold quicksort.sort
  step*
  all_goals (first | simp_all | scalar_tac | assumption)
  all_goals (first
    | (constructor <;> (first | assumption | scalar_tac | (exact Perm.trans (by assumption) (by assumption))))
    | (exact ⟨by assumption, by scalar_tac⟩))

/-! ## Correctness: both produce sorted permutations -/

@[step]
theorem inner_loop_sorted (v : alloc.vec.Vec Std.U32) (j : Std.Usize) (n : Nat)
    (hj : j.val ≤ n) (hn : n < v.length)
    (hpre : ∀ a b : Nat, a < b → b < j.val → v.v[a]! ≤ v.v[b]!)
    (hsuf : ∀ a b : Nat, j.val < a → a < b → b ≤ n → v.v[a]! ≤ v.v[b]!)
    (hps : ∀ a b : Nat, a < j.val → j.val < b → b ≤ n → v.v[a]! ≤ v.v[b]!)
    (hle : ∀ k : Nat, j.val < k → k ≤ n → v.v[j.val]! ≤ v.v[k]!) :
    insertion_sort.sort_loop0_loop0 v j ⦃ v' =>
      v'.v.Perm v.v ∧ v'.length = v.length ∧
      (∀ a b : Nat, a < b → b ≤ n → v'.v[a]! ≤ v'.v[b]!) ⦄ := by
  unfold insertion_sort.sort_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.U32 × Std.Usize) => x.2.val)
    (inv := fun ⟨w, k⟩ =>
      k.val ≤ n ∧ n < w.length ∧ w.v.Perm v.v ∧ w.length = v.length ∧
      (∀ a b : Nat, a < b → b < k.val → w.v[a]! ≤ w.v[b]!) ∧
      (∀ a b : Nat, k.val < a → a < b → b ≤ n → w.v[a]! ≤ w.v[b]!) ∧
      (∀ a b : Nat, a < k.val → k.val < b → b ≤ n → w.v[a]! ≤ w.v[b]!) ∧
      (∀ m : Nat, k.val < m → m ≤ n → w.v[k.val]! ≤ w.v[m]!))
  · intro ⟨w, k⟩ ⟨hkn, hnw, hperm_w, hlen_w, hpre_w, hsuf_w, hps_w, hle_w⟩
    unfold insertion_sort.sort_loop0_loop0.body
    have done_case : ∀ (hle_prev : k.val = 0 ∨ w.v[k.val - 1]! ≤ w.v[k.val]!),
        w.v.Perm v.v ∧ w.length = v.length ∧ (∀ a b, a < b → b ≤ n → w.v[a]! ≤ w.v[b]!) := by
      intro hcase
      refine ⟨hperm_w, hlen_w, fun a b hab hbn => ?_⟩
      by_cases hak : a < k.val
      · by_cases hbk : b < k.val
        · exact hpre_w a b hab hbk
        · by_cases hbk2 : b = k.val
          · subst hbk2
            cases hcase with
            | inl h0 => simp [h0] at hak
            | inr hle_kk =>
              by_cases hak2 : a + 1 = k.val
              · have : a = k.val - 1 := by omega
                rw [this]; exact hle_kk
              · exact le_trans (hpre_w a (k.val - 1) (by scalar_tac) (by scalar_tac)) hle_kk
          · exact hps_w a b hak (by omega) hbn
      · by_cases hak2 : a = k.val
        · subst hak2; exact hle_w b (by omega) hbn
        · exact hsuf_w a b (by omega) hab hbn
    step*
    all_goals (first
      | scalar_tac
      | (exact done_case (Or.inl (by scalar_tac)))
      | (exact done_case (Or.inr (by exact le_of_not_gt (by assumption))))
      | (-- Swap+continue case
         have hkgt : k.val > 0 := by scalar_tac
         have hkn' : k.val - 1 ≤ n := by scalar_tac
         have hkl : k.val < w.v.length := by scalar_tac
         have hk1l : k.val - 1 < w.v.length := by scalar_tac
         have hmeas : k.val - 1 < k.val := by scalar_tac
         have hgt : w.v[k.val - 1]! > w.v[k.val]! := by scalar_tac
         have hperm_s := (list_general_swap_perm w.v k.val (k.val - 1) hkl hk1l).trans hperm_w
         simp_all only [alloc.vec.Vec.set, alloc.vec.Vec.v, alloc.vec.Vec.length]
         refine ⟨by first | trivial | scalar_tac, by first | trivial | scalar_tac, ?_,
                 by first | trivial | scalar_tac, ?_, ?_, ?_, ?_, by first | trivial | scalar_tac⟩
         · trivial
         all_goals agrind))
  · exact ⟨hj, hn, Perm.refl _, rfl, hpre, hsuf, hps, hle⟩

theorem insertion_sort_correct (v : alloc.vec.Vec Std.U32) :
    insertion_sort.sort v ⦃ v' =>
      Pairwise (· ≤ ·) v'.v ∧ v'.v.Perm v.v ⦄ := by
  unfold insertion_sort.sort
  unfold insertion_sort.sort_loop0
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.U32 × Std.Usize) => x.1.length - x.2.val)
    (inv := fun ⟨w, k⟩ => w.v.Perm v.v ∧ w.length = v.length ∧
            (∀ a b : Nat, a < b → b < k.val → w.v[a]! ≤ w.v[b]!))
  · intro ⟨v', i'⟩ ⟨hperm', hlen', hsorted'⟩
    unfold insertion_sort.sort_loop0.body
    simp only [alloc.vec.Vec.len]
    split
    · step*
      all_goals (first
        | scalar_tac
        | (intro a b <;> intro <;> exact hsorted' a b (by scalar_tac) (by scalar_tac))
        | (exact ⟨v1_post1.trans hperm', by scalar_tac,
                  fun a b hab hb => v1_post3 a b hab (by scalar_tac), by scalar_tac⟩))
    · constructor
      · rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        rw [← getElem_bang_eq _ _ ha, ← getElem_bang_eq _ _ hb]
        exact hsorted' a b hab (by scalar_tac)
      · exact hperm'
  · exact ⟨Perm.refl _, rfl, fun a b _ hb => by simp at hb; omega⟩

/-! ## Quicksort sortedness -/

@[step]
theorem partition_loop_full
    (v : alloc.vec.Vec Std.U32) (high : Std.Usize) (pivot : Std.U32)
    (i j : Std.Usize)
    (hhigh : high.val < v.length) (hi : i.val ≤ j.val) (hj : j.val ≤ high.val)
    (hpivot : v.v[high.val]! = pivot)
    (hle : ∀ k : Nat, i.val ≤ k → k < i.val → v.v[k]! ≤ pivot)
    (hgt : ∀ k : Nat, i.val ≤ k → k < j.val → v.v[k]! > pivot) :
    quicksort.partition_loop v high pivot i j ⦃ (v', p) =>
      v'.v.Perm v.v ∧ v'.length = v.length ∧
      i.val ≤ p.val ∧ p.val ≤ high.val ∧
      v'.v[high.val]! = pivot ∧
      (∀ k : Nat, i.val ≤ k → k < p.val → v'.v[k]! ≤ pivot) ∧
      (∀ k : Nat, p.val ≤ k → k < high.val → v'.v[k]! > pivot) ⦄ := by
  unfold quicksort.partition_loop
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Std.U32 × Std.Usize × Std.Usize) => high.val - x.2.2.val)
    (inv := fun ⟨w, ii, jj⟩ => w.v.Perm v.v ∧ w.length = v.length ∧
            i.val ≤ ii.val ∧ ii.val ≤ jj.val ∧ jj.val ≤ high.val ∧ high.val < w.length ∧
            w.v[high.val]! = pivot ∧
            (∀ k : Nat, i.val ≤ k → k < ii.val → w.v[k]! ≤ pivot) ∧
            (∀ k : Nat, ii.val ≤ k → k < jj.val → w.v[k]! > pivot))
  · intro ⟨v', ii, jj⟩ ⟨hperm', hlen', hilo, hii, hjj, hhigh', hpivot', hle', hgt'⟩
    unfold quicksort.partition_loop.body
    step*
    all_goals (first
      | scalar_tac
      | (exact ⟨hperm', hlen', hilo, by scalar_tac, hpivot', hle',
               fun k hk1 hk2 => hgt' k (by scalar_tac) (by scalar_tac)⟩)
      | (-- Swap case
         have hil : ii.val < v'.v.length := by scalar_tac
         have hjl : jj.val < v'.v.length := by scalar_tac
         have hswap_perm := (list_general_swap_perm v'.v ii.val jj.val hil hjl).trans hperm'
         have hlen_s : v'.v.length = v.length := by scalar_tac
         have hmeas : high.val - (jj.val + 1) < high.val - jj.val := by scalar_tac
         simp_all only [alloc.vec.Vec.set, alloc.vec.Vec.v, alloc.vec.Vec.length]
         refine ⟨by first | trivial | scalar_tac, by first | trivial | scalar_tac,
                 by first | trivial | scalar_tac, by first | trivial | scalar_tac,
                 by first | trivial | scalar_tac, by first | trivial | scalar_tac,
                 ?_, ?_, ?_, by first | trivial | scalar_tac⟩
         all_goals agrind)
      | agrind
      | (refine ⟨hperm', hlen', hilo, by scalar_tac, by scalar_tac, by scalar_tac,
                 hpivot', hle', ?_, by scalar_tac⟩
         intro k hk1 hk2
         by_cases hkj : k < jj.val
         · exact hgt' k hk1 hkj
         · have : k = jj.val := by omega
           subst this; scalar_tac))
  · exact ⟨Perm.refl _, rfl, le_refl _, hi, hj, hhigh, hpivot, hle, hgt⟩

@[step]
theorem partition_full
    (v : alloc.vec.Vec Std.U32) (low high : Std.Usize)
    (hlow : low.val ≤ high.val) (hhigh : high.val < v.length) :
    quicksort.partition v low high ⦃ (p, v') =>
      v'.v.Perm v.v ∧ v'.length = v.length ∧
      low.val ≤ p.val ∧ p.val ≤ high.val ∧
      (∀ k : Nat, low.val ≤ k → k < p.val → v'.v[k]! ≤ v'.v[p.val]!) ∧
      (∀ k : Nat, p.val < k → k ≤ high.val → v'.v[k]! ≥ v'.v[p.val]!) ⦄ := by
  unfold quicksort.partition
  step -- get pivot
  step -- partition_loop
  rename_i ret hret
  obtain ⟨hp1, hl1, _, hihi, hpivot_eq, hle_pivot, hgt_pivot⟩ := hret
  have hp_lt : ret.2.val < ret.1.length := by scalar_tac
  have hh_lt : high.val < ret.1.length := by scalar_tac
  step*
  all_goals (try scalar_tac)
  all_goals (
    have hswap_perm := (list_general_swap_perm ret.1.v ret.2.val high.val hp_lt hh_lt).trans hp1
    first
    | (simp_all only [alloc.vec.Vec.set, alloc.vec.Vec.v, alloc.vec.Vec.length]
       exact hswap_perm)
    | (simp_all only [alloc.vec.Vec.set, alloc.vec.Vec.v, alloc.vec.Vec.length]
       refine ⟨by trivial, by first | trivial | omega | scalar_tac, by first | trivial | assumption | omega | scalar_tac,
              by first | trivial | assumption | omega | scalar_tac, by agrind, by agrind⟩))

/-- If l₂ ~ l₁ and elements at positions ≥ p are unchanged,
    any bound on elements at positions < p in l₁ transfers to l₂. -/
theorem perm_frame_bound {p : Nat} {x : Std.U32}
    {l₁ l₂ : List Std.U32} (hp : p ≤ l₁.length)
    (hperm : l₂.Perm l₁)
    (hframe : ∀ k, p ≤ k → k < l₁.length → l₂[k]! = l₁[k]!)
    (hbound : ∀ k, k < p → k < l₁.length → l₁[k]! ≤ x)
    (ha : a < p) (hal : a < l₂.length) : l₂[a]! ≤ x := by
  have hlen := hperm.length_eq
  have hdrop_eq : l₂.drop p = l₁.drop p := by
    apply List.ext_getElem (by simp [List.length_drop, hlen]) fun i h1 h2 => ?_
    simp only [List.getElem_drop]
    have hi1 : p + i < l₂.length := by simp [List.length_drop] at h1; omega
    have hi2 : p + i < l₁.length := by simp [List.length_drop] at h2; omega
    rw [← getElem_bang_eq _ _ hi1, ← getElem_bang_eq _ _ hi2]
    exact hframe _ (by omega) hi2
  have htake_perm : (l₂.take p).Perm (l₁.take p) :=
    (List.perm_append_right_iff _).mp
      (hdrop_eq ▸ (List.take_append_drop p l₂).symm ▸ (List.take_append_drop p l₁).symm ▸ hperm)
  have hmem : l₂[a]! ∈ l₁.take p := by
    have ha_take : a < (l₂.take p).length := by simp [List.length_take]; omega
    rw [getElem_bang_eq _ _ hal]
    rw [show l₂[a] = (l₂.take p)[a] from by simp [List.getElem_take]]
    exact htake_perm.subset (List.getElem_mem ha_take)
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hmem
  have hj_p : j < p := by simp [List.length_take] at hj; omega
  have : l₂[a]! = l₁[j]! := by
    simp only [getElem_bang_eq _ _ hal, getElem_bang_eq _ _ (show j < l₁.length by omega)]
    rw [hjv]; simp [List.getElem_take]
  rw [this]; exact hbound j hj_p (by omega)


























/-- Dual: elements at positions > p satisfy a lower bound. -/
theorem perm_frame_bound_ge {p : Nat} {x : Std.U32}
    {l₁ l₂ : List Std.U32} (hp : p < l₁.length)
    (hperm : l₂.Perm l₁)
    (hframe : ∀ k, k ≤ p → k < l₁.length → l₂[k]! = l₁[k]!)
    (hbound : ∀ k, p < k → k < l₁.length → l₁[k]! ≥ x)
    (ha : p < a) (hal : a < l₂.length) : l₂[a]! ≥ x := by
  have hlen := hperm.length_eq
  have htake_eq : l₂.take (p + 1) = l₁.take (p + 1) := by
    apply List.ext_getElem (by simp [List.length_take, hlen]) fun i h1 h2 => ?_
    simp only [List.getElem_take]
    have hi1 : i < l₂.length := by simp [List.length_take] at h1; omega
    have hi2 : i < l₁.length := by simp [List.length_take] at h2; omega
    have hi_le : i ≤ p := by simp [List.length_take] at h1; omega
    rw [← getElem_bang_eq _ _ hi1, ← getElem_bang_eq _ _ hi2]
    exact hframe _ hi_le hi2
  have hdrop_perm : (l₂.drop (p + 1)).Perm (l₁.drop (p + 1)) :=
    (List.perm_append_left_iff _).mp
      (htake_eq ▸ (List.take_append_drop (p + 1) l₂).symm ▸ (List.take_append_drop (p + 1) l₁).symm ▸ hperm)
  have hmem : l₂[a]! ∈ l₁.drop (p + 1) := by
    rw [getElem_bang_eq _ _ hal]
    exact hdrop_perm.subset (List.getElem_mem (by simp only [List.length_drop]; omega))
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hmem
  rw [← hjv]; simp only [List.getElem_drop, ← getElem_bang_eq]
  exact hbound (p + 1 + j) (by omega) (by simp only [List.length_drop] at hj; omega)






























@[step]
theorem quicksort_range_full
    (v : alloc.vec.Vec Std.U32) (low high : Std.Usize)
    (hhigh : high.val < v.length) :
    quicksort.quicksort_range v low high ⦃ v' =>
      v'.v.Perm v.v ∧ v'.length = v.length ∧
      (∀ a b : Nat, low.val ≤ a → a < b → b ≤ high.val → v'.v[a]! ≤ v'.v[b]!) ∧
      (∀ k : Nat, (k < low.val ∨ high.val < k) → k < v.length → v'.v[k]! = v.v[k]!) ⦄ := by
  unfold quicksort.quicksort_range
  split
  · simp_all; intro a b ha hab hb; omega
  · rename_i hlt; push_neg at hlt
    step* <;> (first
      | scalar_tac
      | (-- After partition + recursive calls, compose results
         -- Extract partition result from context
         obtain ⟨hp_part, hl_part, hlo_p, hhi_p, hle_p, hge_p⟩ := ‹_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _›
         simp_all only [alloc.vec.Vec.v, alloc.vec.Vec.length]
         refine ⟨by (first | (exact Perm.trans (by assumption) (Perm.trans (by assumption) hp_part))
                            | (exact Perm.trans (by assumption) hp_part)
                            | exact hp_part),
                 by scalar_tac, ?sorted, ?frame⟩
         case sorted =>
           intro a b ha hab hb
           -- We have partition ordering + recursive sort + frame conditions
           -- after simp_all has normalized everything.
           -- The key hypotheses (auto-named by step*) include:
           -- • Partition: hle_p (left ≤ pivot), hge_p (right ≥ pivot)
           -- • Left sort: sorted on [low, p-1], frame outside [low, p-1]
           -- • Right sort: sorted on [p+1, high], frame outside [p+1, high]
           -- Case split: are a,b both left of p, both right, or spanning?
           -- Use the frame conditions to show pivot value is preserved.
           -- Then chain: left[a] ≤ pivot ≤ right[b]
           -- All ∀-quantified hypotheses are in context after simp_all.
           -- Try: by_cases + apply the right hypothesis + omega for bounds
           set_option maxHeartbeats 1600000000 in grind
         case frame =>
           intro k hk hkl
           set_option maxHeartbeats 1600000000 in grind))
termination_by high.val - low.val
decreasing_by all_goals scalar_decr_tac

theorem quicksort_correct (v : alloc.vec.Vec Std.U32) :
    quicksort.sort v ⦃ v' =>
      Pairwise (· ≤ ·) v'.v ∧ v'.v.Perm v.v ⦄ := by
  unfold quicksort.sort
  simp only [alloc.vec.Vec.len]
  split
  · -- len ≤ 1: trivially sorted
    simp_all only [alloc.vec.Vec.v]
    constructor
    · cases hv : v.v with
      | nil => simp_all [alloc.vec.Vec.v]
      | cons a t => cases t with
        | nil => simp_all [alloc.vec.Vec.v]
        | cons b _ => simp_all [alloc.vec.Vec.v, List.length_cons]
    · exact Perm.refl _
  · -- len > 1: use quicksort_range_full
    step*
    all_goals (first
      | scalar_tac
      | (simp_all only [alloc.vec.Vec.v, alloc.vec.Vec.length]
         constructor
         · rw [List.pairwise_iff_getElem]
           intro a b ha hb hab
           rw [← getElem_bang_eq _ _ ha, ← getElem_bang_eq _ _ hb]
           exact v'_post3 a b (by scalar_tac) hab (by scalar_tac)
         · trivial))

/-! ## Main equivalence -/

theorem spec_to_exists {α : Type} {x : Result α} {p : α → Prop}
    (h : WP.spec x p) : ∃ v, x = ok v ∧ p v := by
  unfold WP.spec WP.theta WP.wp_return at h
  match x with
  | ok v => exact ⟨v, rfl, h⟩
  | fail e => exact absurd h id
  | div => exact absurd h id

theorem sorted_perm_eq (l₁ l₂ : List Std.U32)
    (h₁ : Pairwise (· ≤ ·) l₁)
    (h₂ : Pairwise (· ≤ ·) l₂)
    (hp : l₁.Perm l₂) : l₁ = l₂ :=
  hp.eq_of_pairwise' h₁ h₂

theorem sort_equiv (v : alloc.vec.Vec Std.U32) :
    insertion_sort.sort v = quicksort.sort v := by
  obtain ⟨v₁, heq₁, hs₁, hp₁⟩ := spec_to_exists (insertion_sort_correct v)
  obtain ⟨v₂, heq₂, hs₂, hp₂⟩ := spec_to_exists (quicksort_correct v)
  rw [heq₁, heq₂]
  exact congrArg ok (Subtype.ext (sorted_perm_eq v₁.v v₂.v hs₁ hs₂ (hp₁.trans hp₂.symm)))
