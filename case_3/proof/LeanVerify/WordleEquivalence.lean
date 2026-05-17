import LeanVerify.Wordle
import Mathlib.Data.Real.Basic

/-!
Equivalence contracts for Wordle guess-ranker optimizations.

`sameGuessCount_of_sameChoices` is the main end-to-end theorem for the
`solve_answer` / "solve one answer" benchmark: if an optimized chooser selects
the same next word as the reference chooser for every candidate list that can be
passed to it, both solvers return the same number of guesses.

The floating-point entropy calculation is intentionally abstracted behind
`ScoreClose`: optimizations may prove or assume that their floating-point scores
are close enough to preserve the reference tie-breaking decision.
-/

namespace LeanVerify.Wordle

structure GuessScore where
  word : Word
  entropyBits : ℝ
  expectedRemaining : ℝ
  isCandidate : Bool

def ScoreClose (eps : ℝ) (reference optimized : GuessScore) : Prop :=
  reference.word = optimized.word ∧
  |reference.entropyBits - optimized.entropyBits| ≤ eps ∧
  |reference.expectedRemaining - optimized.expectedRemaining| ≤ eps ∧
  reference.isCandidate = optimized.isCandidate

def ChoicePreservingUnderTolerance (eps : ℝ)
    (referenceScores optimizedScores : List GuessScore)
    (referenceChoice optimizedChoice : Option Word) : Prop :=
  (∀ optimized, optimized ∈ optimizedScores →
    ∃ reference, reference ∈ referenceScores ∧ ScoreClose eps reference optimized) →
  referenceChoice = optimizedChoice

structure SolverOptimization (score : ScoreFn) where
  referenceChoose : ChooseFn
  optimizedChoose : ChooseFn
  same_choice :
    ∀ words candidates,
      referenceChoose words candidates = optimizedChoose words candidates

theorem sameSteps_of_sameChoices
    (score : ScoreFn) (opt : SolverOptimization score)
    (words : List Word) (answer : Word) :
    solveAnswerWithSteps score opt.referenceChoose words answer =
    solveAnswerWithSteps score opt.optimizedChoose words answer := by
  exact solveAnswerWithSteps_congr_choose
    score opt.referenceChoose opt.optimizedChoose words answer
    (fun candidates => opt.same_choice words candidates)

theorem sameGuessCount_of_sameChoices
    (score : ScoreFn) (opt : SolverOptimization score)
    (words : List Word) (answer : Word) :
    solveAnswer score opt.referenceChoose words answer =
    solveAnswer score opt.optimizedChoose words answer := by
  exact solveAnswer_congr_choose
    score opt.referenceChoose opt.optimizedChoose words answer
    (fun candidates => opt.same_choice words candidates)

theorem sameGuessCount_from_tolerance_contract
    (score : ScoreFn)
    (referenceChoose optimizedChoose : ChooseFn)
    (eps : ℝ)
    (referenceScores optimizedScores : List Word → List Word → List GuessScore)
    (choice_from_tolerance :
      ∀ words candidates,
        ChoicePreservingUnderTolerance eps
          (referenceScores words candidates)
          (optimizedScores words candidates)
          (referenceChoose words candidates)
          (optimizedChoose words candidates))
    (scores_close :
      ∀ words candidates optimized,
        optimized ∈ optimizedScores words candidates →
        ∃ reference,
          reference ∈ referenceScores words candidates ∧
          ScoreClose eps reference optimized)
    (words : List Word) (answer : Word) :
    solveAnswer score referenceChoose words answer =
    solveAnswer score optimizedChoose words answer := by
  apply solveAnswer_congr_choose
  intro candidates
  exact choice_from_tolerance words candidates (scores_close words candidates)

end LeanVerify.Wordle
