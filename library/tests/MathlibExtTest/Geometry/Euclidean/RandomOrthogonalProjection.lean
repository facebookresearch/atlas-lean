/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Euclidean.RandomOrthogonalProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for random orthogonal projection
-/

namespace MathlibExtTest.Geometry.Euclidean.RandomOrthogonalProjection

open MeasureTheory RandomProjection

local notation "Plane" => EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)

-- In dimension two the first coordinate is multiplied by √2; the second is discarded.
example (x : Plane) :
    project (LinearIsometryEquiv.refl ℝ Plane) x 0 = Real.sqrt 2 * x (.inl 0) := by
  change Real.sqrt (((1 : ℕ) + ((1 : ℕ) : ℝ)) / (1 : ℕ)) * x (.inl 0) = _
  norm_num

variable {k l : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

local notation "V" => EuclideanSpace ℝ (Fin k ⊕ Fin l)

-- The non-strict lower event has probability one at zero, so the nonzero proviso matters.
example (R : Ω → V ≃ₗᵢ[ℝ] V) (ε : ℝ) :
    μ.real {ω | ‖project (R ω) 0‖ ^ 2 ≤ (1 - ε) * ‖(0 : V)‖ ^ 2} = 1 := by simp

-- The combined tail bound decays exponentially in k ε².
example (R : Ω → V ≃ₗᵢ[ℝ] V) (hR : IsUniform μ R) (hk : 0 < k) (hl : 0 < l)
    {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1) {x : V} (hx : x ≠ 0) :
    μ.real {ω | ¬((1 - ε) * ‖x‖ ^ 2 ≤ ‖project (R ω) x‖ ^ 2 ∧
      ‖project (R ω) x‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2)} ≤ 2 * Real.exp (-(k : ℝ) * ε ^ 2 / 12) := by
  refine ((statement hR hk hl h₀ h₁).1 x hx).2.2.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  linarith [show 0 ≤ (k : ℝ) * ε ^ 2 * (1 - ε) from
    mul_nonneg (by positivity) (sub_nonneg.mpr h₁.le)]

-- The same frame works for every pair, including at the dimension threshold.
example (R : Ω → V ≃ₗᵢ[ℝ] V) (hR : IsUniform μ R) (hk : 0 < k) (hl : 0 < l)
    {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1) (X : Finset V) (hX : X.Nonempty)
    (hd : 4 / (ε ^ 2 / 2 - ε ^ 3 / 3) * Real.log X.card ≤ (k : ℝ)) :
    1 / (X.card : ℝ) ≤ μ.real {ω | ∀ x ∈ X, ∀ y ∈ X,
      (1 - ε) * ‖x - y‖ ^ 2 ≤ ‖project (R ω) x - project (R ω) y‖ ^ 2 ∧
      ‖project (R ω) x - project (R ω) y‖ ^ 2 ≤ (1 + ε) * ‖x - y‖ ^ 2} := by
  simpa only [map_sub] using (statement hR hk hl h₀ h₁).2 X hX.card_pos hd

end MathlibExtTest.Geometry.Euclidean.RandomOrthogonalProjection
