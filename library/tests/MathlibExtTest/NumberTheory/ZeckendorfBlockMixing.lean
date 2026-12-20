/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfBlockMixing

/-! # Tests for Zeckendorf blocks and their variation bound -/

open MetaMathlibExt MeasureTheory

-- 17 = F₇ + F₄ + F₂. The low block comes first but its indices are decreasing.
private lemma blocks : zeckBlocks 17 = [[4, 2], [7]] := by
  have h : Nat.zeckendorf 17 = [7, 4, 2] :=
    Nat.zeckendorf_sum_fib (l := [7, 4, 2]) (by unfold List.IsZeckendorfRep; decide)
  rw [zeckBlocks, h]
  rfl

example : zeckBlockPrefix 17 1 = 4 ∧ zeckBlockPrefix 17 2 = 17 ∧
    zeckBlockPrefix 17 3 = 17 := by
  simp only [zeckBlockPrefix, blocks]
  decide

example (n : ℕ) : zeckBlockPrefix 0 n = 0 := by
  simp [zeckBlockPrefix, zeckBlocks_zero]

-- Observe one variation on either side of the cut, with the second evaluated
-- after the first shift, not at the original point.
example (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (hX : μ zeckAdicᶜ = 0)
    (hT : MeasurePreserving zeckOdometer μ μ) :
    let A := {x | zeckAdicVariation 4 x = 1}
    let B := {x | zeckAdicVariation 13 (zeckOdometer^[4] x) = 0}
    |(μ (A ∩ B)).toReal - (μ A).toReal * (μ B).toReal| ≤
      12 * (1 - 1 / Real.goldenRatio ^ 8) ^ (((1 : ℕ) : ℝ) / 6) + 1 / Real.goldenRatio ^ (2 * 1 : ℕ) := by
  intro A B
  apply zeckBlockAction_alpha_mixing μ hX hT (r := 17) (k := 1) (p := 1)
    (by decide) (by decide) (by decide)
  · refine MeasurableSpace.measurableSet_iSup.mpr (.basic _ ⟨1, ?_⟩)
    refine MeasurableSpace.measurableSet_iSup.mpr (.basic _ ⟨by rw [blocks]; decide, ?_⟩)
    refine ⟨{1}, measurableSet_singleton _, ?_⟩
    simp only [zeckBlockPrefix, blocks]
    rfl
  · refine MeasurableSpace.measurableSet_iSup.mpr (.basic _ ⟨2, ?_⟩)
    refine MeasurableSpace.measurableSet_iSup.mpr (.basic _ ⟨by rw [blocks]; decide, ?_⟩)
    refine ⟨{0}, measurableSet_singleton _, ?_⟩
    simp only [zeckBlockPrefix, blocks]
    rfl
