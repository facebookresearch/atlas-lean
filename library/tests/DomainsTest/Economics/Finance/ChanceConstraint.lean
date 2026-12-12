/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.ChanceConstraint
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-! # Tests for joint chance constraints -/

open MeasureTheory Domains.Economics.Finance
open scoped BigOperators ENNReal

namespace DomainsTest.ChanceConstraint

private def scores (i : Bool) (x : ℝ) (_ : Unit) : ℝ := if i then x else 0

-- At x = 1 only the `true` constraint violates its threshold. Both budgets are tight.
example : JointChanceConstraint (Measure.dirac ()) scores 1 1 := by
  let budget (i : Bool) : ℝ≥0∞ := if i then 1 else 0
  apply jointChanceConstraint_of_violationBudgets (budget := budget)
  · intro i
    cases i
    · simp [scores, budget]
    · simpa [budget] using (Measure.dirac_apply_of_mem (s := {ω : Unit | 0 < scores true 1 ω})
        (by simp [scores])).le
  · simp [budget]

-- Equality with the threshold does not count as a violation.
example : JointChanceConstraint (Measure.dirac ()) scores 0 0 := by
  apply jointChanceConstraint_of_violationBudgets (budget := fun _ ↦ 0)
  · intro i
    simp [scores]
  · simp

-- A positive score on the sole supported outcome cannot meet a zero joint budget.
example : ¬ JointChanceConstraint (Measure.dirac ()) scores 0 1 := by
  intro h
  change Measure.dirac () (⋃ i, {ω | 0 < scores i 1 ω}) ≤ 0 at h
  have hmem : () ∈ ⋃ i, {ω | 0 < scores i 1 ω} :=
    Set.mem_iUnion.mpr ⟨true, by simp [scores]⟩
  rw [Measure.dirac_apply_of_mem hmem] at h
  exact (not_le_of_gt (zero_lt_one : (0 : ℝ≥0∞) < 1)) h

private def overlappingScores (_ : Bool) (_ : Unit) (ω : Bool) : ℝ := if ω then 1 else 0

-- Both constraints fail on the same outcome, whose probability is 1/4.
example : JointChanceConstraint
    ((1 / 4 : ℝ≥0∞) • Measure.dirac true + (3 / 4 : ℝ≥0∞) • Measure.dirac false)
    overlappingScores (1 / 4 + 1 / 4) () := by
  apply jointChanceConstraint_of_violationBudgets (budget := fun _ ↦ (1 / 4 : ℝ≥0∞))
  · intro i
    have hs : {ω | 0 < overlappingScores i () ω} = {true} := by
      ext b
      cases b <;> simp [overlappingScores]
    simp [hs]
  · simp only [Fintype.sum_bool, le_refl]

end DomainsTest.ChanceConstraint
