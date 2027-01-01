/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.ExponentialTailStrip

/-! Tests for `holomorphy_and_decay_between_exponential_tail_rates` and its general form
`holomorphy_and_decay_of_exponential_tail_bounds`: the normalization of the
transform `F z = (2π)⁻¹ ∫ u x e^{-i x z} dx`, and the indicator of `[0, 1]`, which is measurable
with exponential tail rates `0 < 1` and constant `e`, so its transform is holomorphic on the strip
`0 < Im z < 1` and tends to zero at infinity within every closed substrip. -/

namespace MathlibExtTest.Analysis.Fourier.ExponentialTailStrip

open MeasureTheory Filter Topology
open MathlibExt.Analysis.Fourier.ExponentialTailStripWanted

/-- The transform in the statement has the normalization above:
`(2π)⁻¹ * Fourier.fourierLaplace u (z / (2π))` is `(2π)⁻¹ ∫ u x e^{-i x z} dx`. -/
example (u : ℝ → ℂ) (z : ℂ) :
    (2 * Real.pi : ℂ)⁻¹ * Fourier.fourierLaplace u (z / (2 * Real.pi)) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ, u x * Complex.exp (-(Complex.I * x * z)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  unfold Fourier.fourierLaplace
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  congr 2
  field_simp

/-- The indicator of `[0, 1]` meets the hypotheses with rates `0 < 1` and constant `e`. -/
theorem indicator_hypotheses :
    let u : ℝ → ℂ := (Set.Icc (0 : ℝ) 1).indicator 1
    AEStronglyMeasurable u volume ∧
      (∀ x : ℝ, x ≤ 0 → ‖u x‖ ≤ Real.exp 1 * Real.exp (-0 * x)) ∧
      ∀ x : ℝ, 0 ≤ x → ‖u x‖ ≤ Real.exp 1 * Real.exp (-1 * x) := by
  intro u
  refine ⟨(measurable_const.indicator measurableSet_Icc).aestronglyMeasurable, fun x _ => ?_,
    fun x hx => ?_⟩
  · have h1 : ‖u x‖ ≤ 1 := by
      simp only [u, Set.indicator, Pi.one_apply]
      split_ifs <;> simp
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  · simp only [u, Set.indicator, Pi.one_apply]
    split_ifs with h
    · rw [norm_one, ← Real.exp_add]
      exact Real.one_le_exp (by linarith [h.2])
    · rw [norm_zero]
      positivity

-- The transform of the indicator of `[0, 1]` is holomorphic on the strip `0 < Im z < 1`.
example : DifferentiableOn ℂ
    (fun z : ℂ => (2 * Real.pi : ℂ)⁻¹ *
      Fourier.fourierLaplace ((Set.Icc (0 : ℝ) 1).indicator 1) (z / (2 * Real.pi)))
    {z : ℂ | 0 < z.im ∧ z.im < 1} :=
  (holomorphy_and_decay_between_exponential_tail_rates indicator_hypotheses.1 zero_lt_one
    (Real.exp_pos 1) indicator_hypotheses.2.1 indicator_hypotheses.2.2).2.1

-- It tends to zero at infinity within the closed substrip `1 / 4 ≤ Im z ≤ 3 / 4`.
example : Tendsto
    (fun z : ℂ => (2 * Real.pi : ℂ)⁻¹ *
      Fourier.fourierLaplace ((Set.Icc (0 : ℝ) 1).indicator 1) (z / (2 * Real.pi)))
    (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 + 1 / 4 ≤ z.im ∧ z.im ≤ 1 - 1 / 4}) (𝓝 0) :=
  (holomorphy_and_decay_between_exponential_tail_rates indicator_hypotheses.1 zero_lt_one
    (Real.exp_pos 1) indicator_hypotheses.2.1 indicator_hypotheses.2.2).2.2 (1 / 4)
    (by norm_num) (by norm_num)

-- The general form uses measurability and the two tail bounds, with no rate order or sign of
-- the constant: the transform of the indicator of `[0, 1]` is again holomorphic on the strip
-- `0 < Im z < 1`.
example : DifferentiableOn ℂ
    (fun z : ℂ => (2 * Real.pi : ℂ)⁻¹ *
      Fourier.fourierLaplace ((Set.Icc (0 : ℝ) 1).indicator 1) (z / (2 * Real.pi)))
    {z : ℂ | 0 < z.im ∧ z.im < 1} :=
  (holomorphy_and_decay_of_exponential_tail_bounds indicator_hypotheses.1
    indicator_hypotheses.2.1 indicator_hypotheses.2.2).2.1

-- At `z = i / 2`, inside the strip, the integrand of the general form is integrable.
example : Integrable (fun x : ℝ =>
    (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℂ) x *
      Complex.exp (-(Complex.I * x * (Complex.I / 2)))) :=
  (holomorphy_and_decay_of_exponential_tail_bounds indicator_hypotheses.1
    indicator_hypotheses.2.1 indicator_hypotheses.2.2).1 (Complex.I / 2) (by norm_num)
    (by norm_num)

end MathlibExtTest.Analysis.Fourier.ExponentialTailStrip
