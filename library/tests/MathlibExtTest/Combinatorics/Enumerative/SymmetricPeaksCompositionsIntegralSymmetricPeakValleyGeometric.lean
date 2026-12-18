/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositionsIntegralSymmetricPeakValleyGeometric

/-! # Tests for expected symmetric peaks and valleys in geometric words -/

open MetaMathlibExt MeasureTheory ProbabilityTheory

namespace MathlibExtTest.Combinatorics.Enumerative.SymmetricPeaksCompositionsIntegralSymmetricPeakValleyGeometric

/-- The fair-coin parameter as an element of the unit interval. -/
noncomputable def halfParam : unitInterval :=
  ⟨(1 / 2 : ℝ), Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩

theorem halfParam_ne_zero : halfParam ≠ 0 := by
  have h12 : ((halfParam : unitInterval) : ℝ) = 1 / 2 := rfl
  intro h
  have hcoe : ((halfParam : unitInterval) : ℝ) = 0 := by rw [h]; rfl
  rw [h12] at hcoe
  norm_num at hcoe

theorem halfParam_ne_one : halfParam ≠ 1 := by
  have h12 : ((halfParam : unitInterval) : ℝ) = 1 / 2 := rfl
  intro h
  have hcoe : ((halfParam : unitInterval) : ℝ) = 1 := by rw [h]; rfl
  rw [h12] at hcoe
  norm_num at hcoe

-- At `n = 5` and `p = 1 / 2` (so `q = 1 / 2`), the four expectations evaluate to
-- `3 / 7`, `1 / 7`, `6 / 7` and `4 / 21`.
example : (∫ x : Fin 5 → ℕ, (symmetricPeakCount (List.ofFn x) : ℝ)
      ∂(Measure.pi fun _ : Fin 5 => geometricMeasure halfParam) = 3 / 7) ∧
    (∫ x : Fin 5 → ℕ, (symmetricValleyCount (List.ofFn x) : ℝ)
      ∂(Measure.pi fun _ : Fin 5 => geometricMeasure halfParam) = 1 / 7) ∧
    (∫ x : Fin 5 → ℕ, (symmetricPeakHeightSum (List.ofFn x) : ℝ)
      ∂(Measure.pi fun _ : Fin 5 => geometricMeasure halfParam) = 6 / 7) ∧
    (∫ x : Fin 5 → ℕ, (symmetricValleyDepthSum (List.ofFn x) : ℝ)
      ∂(Measure.pi fun _ : Fin 5 => geometricMeasure halfParam) = 4 / 21) := by
  obtain ⟨h1, h2, h3, h4⟩ := integral_symmetricPeakValley_geometric 5 (by norm_num)
    halfParam halfParam_ne_zero halfParam_ne_one
  have hp : ((halfParam : unitInterval) : ℝ) = 1 / 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1' : ∫ x : Fin 5 → ℕ, (symmetricPeakCount (List.ofFn x) : ℝ)
        ∂(Measure.pi fun _ : Fin 5 => geometricMeasure halfParam)
        = (halfParam : ℝ) ^ 2 * (1 - (halfParam : ℝ))
          / (1 - (1 - (halfParam : ℝ)) ^ 3) * ((5 : ℕ) - 2) := h1
    rw [h1', hp]
    norm_num
  · have h2' : ∫ x : Fin 5 → ℕ, (symmetricValleyCount (List.ofFn x) : ℝ)
        ∂(Measure.pi fun _ : Fin 5 => geometricMeasure halfParam)
        = (halfParam : ℝ) ^ 2
          * (1 / (1 - (1 - (halfParam : ℝ)) ^ 2) - 1 / (1 - (1 - (halfParam : ℝ)) ^ 3))
          * ((5 : ℕ) - 2) := h2
    rw [h2', hp]
    norm_num
  · have h3' : ∫ x : Fin 5 → ℕ, (symmetricPeakHeightSum (List.ofFn x) : ℝ)
        ∂(Measure.pi fun _ : Fin 5 => geometricMeasure halfParam)
        = (halfParam : ℝ) * (1 - (halfParam : ℝ)) / (1 - (1 - (halfParam : ℝ)) ^ 3)
          * ((5 : ℕ) - 2) := h3
    rw [h3', hp]
    norm_num
  · have h4' : ∫ x : Fin 5 → ℕ, (symmetricValleyDepthSum (List.ofFn x) : ℝ)
        ∂(Measure.pi fun _ : Fin 5 => geometricMeasure halfParam)
        = (1 - (halfParam : ℝ))
          * ((halfParam : ℝ) / (1 - (1 - (halfParam : ℝ)) ^ 3)
            - 1 / (1 + (1 - (halfParam : ℝ))) ^ 2) * ((5 : ℕ) - 2) := h4
    rw [h4', hp]
    norm_num

end MathlibExtTest.Combinatorics.Enumerative.SymmetricPeaksCompositionsIntegralSymmetricPeakValleyGeometric
