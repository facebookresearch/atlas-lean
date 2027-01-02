/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.ScottishBook163
import MathlibExt.MeasureTheory.ScottishBook163.Example

/-!
# Tests for the counterexample to von Neumann's sufficiency claim

Exercise both the clopen construction and its separated completion. The final test extracts
a counterexample in a higher universe from the public refutation.
-/

open MathlibExt.MeasureTheory MathlibExt.MeasureTheory.Talagrand
open MathlibExt.MeasureTheory.ScottishBook163Wanted
open scoped ENNReal

-- At the terminal truncation the base family costs at least 32, and the final limit still
-- costs at least 16 at every layer.
example (p : ℕ) : 32 ≤ coverCost (stage p p) ⊤ ∧ 16 ≤ limitCost p ⊤ :=
  ⟨by simpa [stage, stages] using baseCost_top, sixteen_le_limitCost p⟩

-- With no marked coordinates there are no forbidden values.
example (z : Point) : avoid ∅ z = ⊤ := by simp [avoid]

-- Freezing the prefix does not change any later coordinate.
example {m i : ℕ} (h : m < i) (u x : Point) : pin m u x i = x i := by simp [pin, h.not_ge]

-- The two rank-one cells exclude one another, and neither costs infinity.
example : Disjoint (cell 1 0) (cell 1 1) ∧ limitCost 1 (cell 1 0) ≠ ⊤ :=
  ⟨disjoint_cell 1 (by decide), limitCost_ne_top _ _⟩

-- Absolute continuity fails for every finitely additive probability on these clopens.
example (m : Event → ℝ) (h0 : m ⊥ = 0) (hn : ∀ x, 0 ≤ m x) (htop : m ⊤ = 1)
    (ha : ∀ x y, Disjoint x y → m (x ⊔ y) = m x + m y) :
    ¬ (∀ ε > 0, ∃ δ > 0, ∀ x, mass x ≤ δ → m x ≤ ε) := by
  intro h
  rw [mass_pathological m h0 hn ha h] at htop
  exact zero_ne_one htop

-- Completion does not collapse the unit to zero.
example : 0 < ‖intoCompletion ⊤‖ := by rw [norm_intoCompletion]; exact mass_top_pos

-- The same completed algebra satisfies both hypotheses in the frozen formulation.
example : SatisfiesCountableChainCondition Completed ∧
    SatisfiesGeneralizedDistributivity Completed := by
  have hpos (x : Completed) (hx : x ≠ ⊥) : 0 < completedSubmeasure.val x := norm_pos_iff.mpr hx
  refine ⟨fun S hS ↦ ?_, completedSubmeasure.diagonal hpos⟩
  exact BooleanSubmeasure.countable_of_exhaustive _ hpos completed_exhaustive S
    (fun x hx y hy hxy ↦ disjoint_iff.mpr (hS x hx y hy hxy))

example : ∃ (B : Type 1) (_instB : CompleteBooleanAlgebra B), SatisfiesCountableChainCondition B ∧
    SatisfiesGeneralizedDistributivity B ∧ ¬ ∃ μ : B → ℝ, IsVonNeumannMeasure B μ := by
  by_contra! h
  exact vonNeumannConditionsNotSufficient.{1} h
