/-!
Proof-of-concept equivalence for the two Rust implementations:

- original: `x + 1`
- optimized: `1 + x`

This is the arithmetic core of the case-study proof.
-/

def add_one_original (x : Nat) : Nat := x + 1

def add_one_optimized (x : Nat) : Nat := 1 + x

theorem add_one_equiv (x : Nat) :
    add_one_original x = add_one_optimized x := by
  unfold add_one_original add_one_optimized
  exact Nat.add_comm x 1
