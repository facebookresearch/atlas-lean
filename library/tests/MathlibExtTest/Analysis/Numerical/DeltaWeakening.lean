/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.DeltaWeakening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Numerical.DeltaWeakening

open MathlibExt.Analysis.Numerical.DeltaWeakening
open Set

private def unitBox : RationalBox 1 := ⟨fun _ => 0, fun _ => 1⟩
private noncomputable def offset (x : Fin 1 → ℝ) (_ : Unit) : ℝ := x 0 - 3 / 2
private def atLeast : PositiveFormula Unit := .atom .nonnegative ()
private def strictlyAbove : PositiveFormula Unit := .atom .positive ()

-- The largest value of the term on [0,1] is −1/2. Thus the closed
-- comparison never holds exactly, but a weakening of 1/2 is attained at x = 1.
example : Answer.unsat.Correct atLeast unitBox offset (1 / 2) ∧
    Answer.deltaSat.Correct atLeast unitBox offset (1 / 2) := by
  rw [both_answers_correct_iff]
  constructor
  · intro h
    obtain ⟨x, hx, hf⟩ := h
    have hu := (hx 0).2
    change x 0 ≤ ((1 : ℚ) : ℝ) at hu
    change -(0 : ℝ) ≤ x 0 - 3 / 2 at hf
    norm_num at hu
    linarith
  · refine ⟨fun _ => 1, ?_, ?_⟩
    · intro i
      norm_num [unitBox]
    · norm_num [atLeast, PositiveFormula.Holds, Comparison.Holds, offset]

-- The weakened strict comparison rejects equality at −δ, even at x = 1.
example : ¬ Answer.deltaSat.Correct strictlyAbove unitBox offset (1 / 2) := by
  rintro ⟨x, hx, hf⟩
  have hu := (hx 0).2
  change x 0 ≤ ((1 : ℚ) : ℝ) at hu
  simp only [strictlyAbove, PositiveFormula.Holds, Comparison.Holds, offset] at hf
  norm_num at hu hf
  linarith

private def mixed : PositiveFormula Bool :=
  .conj (.atom .equalZero false) (.disj (.atom .positive true) (.atom .nonnegative false))

-- An equality reaches its absolute-value budget. Only the second disjunct is true.
example : mixed.Holds (fun b => if b then -1 else -1 / 2) (1 / 2) := by
  norm_num [mixed, PositiveFormula.Holds, Comparison.Holds]

-- Just one true conjunct (the strict comparison) does not make the formula true.
example : ¬ mixed.Holds (fun b => if b then 1 else -1 / 2) (1 / 4) := by
  norm_num [mixed, PositiveFormula.Holds, Comparison.Holds]

-- The equality also rejects positive values above the absolute-value budget.
example : ¬ Comparison.equalZero.Holds (1 / 2) (3 / 4) := by
  norm_num [Comparison.Holds]

-- The comparison thresholds move in the opposite direction for negative tolerance.
-- At t = 1 the closed inequality still holds, the strict inequality does not,
-- and the equality atom rejects even t = 0.
example : Comparison.nonnegative.Holds (-1) 1 ∧ ¬ Comparison.positive.Holds (-1) 1 ∧
    ¬ Comparison.equalZero.Holds (-1) 0 := by
  norm_num [Comparison.Holds]

-- A genuinely satisfying assignment rules out the `unsat` answer.
example : ¬ Answer.unsat.Correct (.atom .equalZero ()) unitBox
    (fun x _ => x 0 - 1) (1 / 4) := by
  intro h
  apply h
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro i
    norm_num [unitBox]
  · norm_num [PositiveFormula.Holds, Comparison.Holds]

-- Both endpoints are admitted by the closed box, including the lower endpoint.
example : unitBox.Contains (fun _ => (0 : ℝ)) := by
  intro i
  norm_num [unitBox]

-- Weakening never widens the variable domain on either side.
example : ¬ unitBox.Contains (fun _ => (-1 : ℝ)) := by
  intro hx
  have hl := (hx 0).1
  norm_num [unitBox] at hl

example : ¬ unitBox.Contains (fun _ => (2 : ℝ)) := by
  intro hx
  have hu := (hx 0).2
  norm_num [unitBox] at hu

-- Inside the weakened strict region a positive slack exists even for t < 0.
example : ∃ s ∈ Ioc (0 : ℝ) 1, |-(1 / 4 : ℝ) - s| ≤ 1 / 2 := by
  apply (positive_holds_iff_exists_slack (by norm_num) (by norm_num) (by norm_num)).mp
  norm_num [Comparison.Holds]

-- At the weakened boundary a closed slack can be zero, but a positive slack
-- would make the signed difference strictly less than −δ.
example : (∃ s ∈ Icc (0 : ℝ) 1, |-(1 / 2 : ℝ) - s| ≤ 1 / 2) ∧
    ¬ (∃ s ∈ Ioc (0 : ℝ) 1, |-(1 / 2 : ℝ) - s| ≤ 1 / 2) := by
  constructor
  · exact ⟨0, by norm_num, by norm_num⟩
  · rintro ⟨s, hs, hb⟩
    have hp := hs.1
    have h := (abs_le.mp hb).1
    linarith

end MathlibExtTest.Analysis.Numerical.DeltaWeakening
