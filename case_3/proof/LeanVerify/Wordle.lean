import Mathlib.Data.List.Basic

/-!
Proof-oriented model of the Wordle solver.

The Rust implementation ranks guesses with floating-point entropy, but the control
flow that determines the number of guesses only depends on which word is chosen
for each candidate set.  This file models that observable behavior directly so
optimized rankers can be proved equivalent by proving that they choose the same
word on the reachable candidate sets.
-/

namespace LeanVerify.Wordle

inductive Mark where
  | gray
  | yellow
  | green
  deriving DecidableEq, Repr

abbrev Word := String
abbrev Pattern := List Mark

abbrev ScoreFn := Word → Word → Pattern
abbrev ChooseFn := List Word → List Word → Option Word

structure SolveStep where
  turn : Nat
  guess : Word
  pattern : Pattern
  deriving DecidableEq, Repr

def filterCandidates (score : ScoreFn) (candidates : List Word)
    (guess : Word) (pattern : Pattern) : List Word :=
  candidates.filter fun candidate => score guess candidate == pattern

def solveAnswerWithSteps.loop (score : ScoreFn) (choose : ChooseFn)
    (words : List Word) (answer : Word) :
    Nat → List Word → Nat → List SolveStep → Option (List SolveStep)
  | 0, _, _, _ => none
  | fuel + 1, candidates, turn, acc =>
      match choose words candidates with
      | none => none
      | some guess =>
          let pattern := score guess answer
          let step := { turn := turn, guess := guess, pattern := pattern }
          let acc' := acc ++ [step]
          if guess = answer then
            some acc'
          else
            let candidates' := filterCandidates score candidates guess pattern
            solveAnswerWithSteps.loop score choose words answer fuel candidates' (turn + 1) acc'

def solveAnswerWithSteps (score : ScoreFn) (choose : ChooseFn)
    (words : List Word) (answer : Word) : Option (List SolveStep) :=
  solveAnswerWithSteps.loop score choose words answer 6 words 1 []

def solveAnswer (score : ScoreFn) (choose : ChooseFn)
    (words : List Word) (answer : Word) : Option Nat :=
  (solveAnswerWithSteps score choose words answer).map List.length

theorem solveAnswerWithSteps_loop_congr_choose
    (score : ScoreFn) (chooseA chooseB : ChooseFn)
    (words : List Word) (answer : Word)
    (hchoose : ∀ candidates, chooseA words candidates = chooseB words candidates) :
    ∀ fuel candidates turn acc,
      solveAnswerWithSteps.loop score chooseA words answer fuel candidates turn acc =
      solveAnswerWithSteps.loop score chooseB words answer fuel candidates turn acc := by
  intro fuel
  induction fuel with
  | zero =>
      intro candidates turn acc
      rfl
  | succ fuel ih =>
      intro candidates turn acc
      unfold solveAnswerWithSteps.loop
      rw [hchoose candidates]
      cases h : chooseB words candidates with
      | none => rfl
      | some guess =>
          by_cases hguess : guess = answer
          · simp [hguess]
          · simp [hguess, ih]

theorem solveAnswerWithSteps_congr_choose
    (score : ScoreFn) (chooseA chooseB : ChooseFn)
    (words : List Word) (answer : Word)
    (hchoose : ∀ candidates, chooseA words candidates = chooseB words candidates) :
    solveAnswerWithSteps score chooseA words answer =
    solveAnswerWithSteps score chooseB words answer := by
  unfold solveAnswerWithSteps
  exact solveAnswerWithSteps_loop_congr_choose score chooseA chooseB words answer hchoose 6 words 1 []

theorem solveAnswer_congr_choose
    (score : ScoreFn) (chooseA chooseB : ChooseFn)
    (words : List Word) (answer : Word)
    (hchoose : ∀ candidates, chooseA words candidates = chooseB words candidates) :
    solveAnswer score chooseA words answer =
    solveAnswer score chooseB words answer := by
  unfold solveAnswer
  rw [solveAnswerWithSteps_congr_choose score chooseA chooseB words answer hchoose]

end LeanVerify.Wordle
