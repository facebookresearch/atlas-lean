/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathlibExt.Probability.SDE.SchemeOrder

/-! # Tests for `MathlibExt.Probability.SDE.SchemeOrder` -/

namespace MathlibExtTest.Probability.SDE.SchemeOrder

open MeasureTheory MathlibExt.Probability.SDEScheme
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Strong order -/

-- Exact approximations have every positive strong order.
example (P : Measure Ω) (X : Ω → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasStrongOrder P X (fun _ ↦ X) γ :=
  ⟨hγ, 0, 0, fun N _ _ ↦ by simp⟩

-- The order is positive by definition.
example (P : Measure Ω) (X : Ω → ℝ) (Xh : ℕ → Ω → ℝ) : ¬ HasStrongOrder P X Xh 0 :=
  fun h ↦ lt_irrefl 0 h.1

-- A deterministic error `N^{-γ}` has strong order `γ`, through the mean-square bound.
example (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasStrongOrder P X (fun N ω ↦ X ω + (N : ℝ) ^ (-γ)) γ := by
  refine hasStrongOrder_of_meanSquare hγ ⟨1, 1, fun N hN _ ↦ ?_⟩
  have hN' : (0 : ℝ) ≤ N := N.cast_nonneg
  have hpow : 0 ≤ (N : ℝ) ^ (-γ) := Real.rpow_nonneg hN' _
  have h2 : ((N : ℝ) ^ (-γ)) ^ 2 = (N : ℝ) ^ (-(2 * γ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN']
    congr 1
    push_cast
    ring
  simp only [add_sub_cancel_left, lintegral_const, measure_univ, mul_one, one_mul]
  rw [Real.eNorm_eq_ofReal hpow, ← ENNReal.ofReal_pow hpow, h2]

-- The step form with `T = 1`.
example (P : Measure Ω) (X : Ω → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    0 < γ ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →
      ∫⁻ ω, ‖X ω - X ω‖ₑ ∂P ≤ ENNReal.ofReal (C * (1 / N) ^ γ) :=
  (hasStrongOrder_iff_step P X (fun _ ↦ X) γ one_pos).mp ⟨hγ, 0, 0, fun N _ _ ↦ by simp⟩

/-! ### Weak order -/

-- For the empty class, every positive order qualifies.
example (μ : ℕ → Measure ℝ) (ν : Measure ℝ) {β : ℝ} (hβ : 0 < β) :
    HasWeakOrder μ ν ∅ β :=
  ⟨hβ, fun _ hg ↦ hg.elim⟩

-- Exact laws have every positive weak order for the integrable test functions.
example (ν : Measure ℝ) {β : ℝ} (hβ : 0 < β) :
    HasWeakOrder (fun _ ↦ ν) ν {g | Integrable g ν} β :=
  ⟨hβ, fun _ hg ↦ ⟨hg, 0, 0, fun N _ _ ↦ ⟨hg, by simp⟩⟩⟩

-- A nonzero error: point masses at `1 / N` approach the point mass at `0` with weak order `1`
-- for the test function `id`, since `|1 / N - 0| = N^(-1)`.
example : HasWeakOrder (fun N : ℕ ↦ Measure.dirac ((N : ℝ)⁻¹)) (Measure.dirac 0) {id} 1 := by
  refine ⟨one_pos, ?_⟩
  rintro g rfl
  refine ⟨integrable_dirac (by simp), 1, 0, fun N _ _ ↦ ⟨integrable_dirac (by simp), ?_⟩⟩
  simp [integral_dirac, Real.rpow_neg_one]

-- A nonintegrable test function rules out every order.
example {β : ℝ} :
    ¬ HasWeakOrder (fun _ ↦ (volume : Measure ℝ)) (volume : Measure ℝ) {fun _ ↦ (1 : ℝ)} β := by
  rintro ⟨_, h⟩
  have := (h _ rfl).1
  rw [integrable_const_iff] at this
  simp only [one_ne_zero, false_or] at this
  exact measure_ne_top volume Set.univ Real.volume_univ

/-! ### Coupled differences -/

-- With `g = id` and `K = 1`: the coupled fine and coarse terminal states.
example {P : Measure Ω} {X Y Z : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    ∫⁻ ω, ‖Y ω - Z ω‖ₑ ^ 2 ∂P ≤
      2 * (∫⁻ ω, ‖Y ω - X ω‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖Z ω - X ω‖ₑ ^ 2 ∂P) := by
  simpa using lintegral_eNorm_lipschitz_sub_sq_le hX hY LipschitzWith.id

end MathlibExtTest.Probability.SDE.SchemeOrder
