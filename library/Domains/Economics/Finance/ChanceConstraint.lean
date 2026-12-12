/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Basic

/-! # Joint chance constraints

Separate risk budgets for a finite family of constraints give a conservative bound on the
probability that at least one of them is violated. The bound does not require independence.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace Domains.Economics.Finance

variable {ι X Ω : Type*} [MeasurableSpace Ω]

/-- A decision `x` satisfies the joint chance constraint with budget `ε` if the measure of
outcomes where at least one score `g i x` is strictly positive is at most `ε`. A score of zero
satisfies the corresponding constraint. For a probability measure `μ`, this bounds the
probability of any violation. -/
def JointChanceConstraint (μ : Measure Ω) (g : ι → X → Ω → ℝ) (ε : ℝ≥0∞) (x : X) : Prop :=
  μ (⋃ i, {ω | 0 < g i x ω}) ≤ ε

/-- Separate upper bounds on the violation risks imply the joint chance constraint if their sum
is at most the joint budget. This is the finite union bound; the events may overlap. -/
lemma jointChanceConstraint_of_violationBudgets [Fintype ι] {μ : Measure Ω} {g : ι → X → Ω → ℝ}
    {ε : ℝ≥0∞} {x : X} {budget : ι → ℝ≥0∞} (h : ∀ i, μ {ω | 0 < g i x ω} ≤ budget i)
    (hbudget : ∑ i, budget i ≤ ε) : JointChanceConstraint μ g ε x := by
  change μ (⋃ i, {ω | 0 < g i x ω}) ≤ ε
  calc
    _ ≤ ∑ i, μ {ω | 0 < g i x ω} := measure_iUnion_fintype_le μ _
    _ ≤ ∑ i, budget i := Finset.sum_le_sum fun i _ ↦ h i
    _ ≤ ε := hbudget

end Domains.Economics.Finance
