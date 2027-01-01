/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseen.VanBeek.PeriodMass
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrating a periodic error against a normal density

For a nonnegative bounded measurable error with the same mass on
every interval of length `H > 0`, bound the integral on the central
period by the maximum of the density times this mass. On either tail,
shifting the argument of the density by up to `H` in the direction
of zero cannot decrease the density. Averaging over these shifts
reduces each tail estimate to the same mass divided by `H`.
-/

public section

namespace BerryEsseen.VanBeek

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real

private theorem density_le {x y : ℝ} (h : y ^ 2 ≤ x ^ 2) :
    gaussianPDFReal 0 1 x ≤ gaussianPDFReal 0 1 y := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith)

/-- The standard Gaussian density is at most `1 / √(2π)` at every
point, by `gaussianPDFReal_def` and `Real.exp_le_exp`. -/
theorem std_density_le (x : ℝ) : gaussianPDFReal 0 1 x ≤ (√(2 * π))⁻¹ := by
  simpa [gaussianPDFReal] using density_le (x := x) (y := 0) (by simpa using sq_nonneg x)

variable {g : ℝ → ℝ} {H C m : ℝ}

private theorem shifted_bound (hg : Measurable g) (hn : ∀ z, 0 ≤ g z)
    (hb : ∀ z, ‖g z‖ ≤ C) (hm : ∀ a, ∫ z in a..a + H, g z = m) {v : ℝ}
    (hv : v ∈ Ioc 0 H) :
    (∫ z, g z ∂gaussianReal 0 1) ≤ (√(2 * π))⁻¹ * m +
      (∫ z, g (z + v) ∂gaussianReal 0 1) + ∫ z, g (z - v) ∂gaussianReal 0 1 := by
  let p := gaussianPDFReal 0 1
  let U := Ioc (-(H / 2)) (H / 2)
  have hh := hv.1.trans_le hv.2
  have hi : Integrable p := integrable_gaussianPDFReal _ _
  have hI : Integrable (U.indicator g) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hb)
  have hmean : (∫ z, U.indicator g z) = m := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le
      (by linarith : -(H / 2) ≤ H / 2)]
    simpa only [show -(H / 2) + H = H / 2 by ring] using hm (-(H / 2))
  have ht : ∀ z, p z * g z ≤ (√(2 * π))⁻¹ * U.indicator g z +
      p (z - v) * g z + p (z + v) * g z := by
    intro z
    have h₁ : 0 ≤ p (z - v) * g z := mul_nonneg (gaussianPDFReal_nonneg ..) (hn _)
    have h₂ : 0 ≤ p (z + v) * g z := mul_nonneg (gaussianPDFReal_nonneg ..) (hn _)
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz]
      exact le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (std_density_le z) (hn _)) h₁) h₂
    rw [indicator_of_notMem hz, mul_zero, zero_add]
    rcases not_and_or.mp hz with hz | hz
    · apply le_add_of_nonneg_of_le h₁
      apply mul_le_mul_of_nonneg_right _ (hn _)
      have hvz : 2 * z + v ≤ 0 := by linarith [hv.2]
      exact density_le (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hv.1.le hvz])
    apply le_add_of_le_of_nonneg _ h₂
    apply mul_le_mul_of_nonneg_right _ (hn _)
    exact density_le (by nlinarith [mul_nonneg hv.1.le (show 0 ≤ 2 * z - v by linarith [hv.2])])
  have hi₀ := hI.const_mul (√(2 * π))⁻¹
  have hi₁ := (hi.comp_sub_right v).mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hb)
  have hi₂ := (hi.comp_add_right v).mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hb)
  have h := integral_mono (hi.mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hb))
    ((hi₀.add hi₁).add hi₂) ht
  rw [integral_add' (hi₀.add hi₁) hi₂, integral_add' hi₀ hi₁,
    integral_const_mul, hmean] at h
  rw [← integral_add_right_eq_self (fun z => p (z - v) * g z) v,
    ← integral_sub_right_eq_self (fun z => p (z + v) * g z) v] at h
  simpa only [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul,
    add_sub_cancel_right, sub_add_cancel, p] using h

/-- Suppose a nonnegative bounded measurable function has mass `m` on
every interval of length `H > 0`. Its integral against the standard
normal law is at most the mass times `1 / √(2π) + 2 / H`. -/
theorem gaussian_period_bound (hH : 0 < H) (hg : Measurable g) (hn : ∀ z, 0 ≤ g z)
    (hb : ∀ z, ‖g z‖ ≤ C) (hm : ∀ a, ∫ z in a..a + H, g z = m) :
    (∫ z, g z ∂gaussianReal 0 1) ≤ (√(2 * π))⁻¹ * m + 2 * m / H := by
  let ν := volume.restrict (Ioc (0 : ℝ) H)
  let G := gaussianReal 0 1
  have hi₁ : Integrable (Function.uncurry fun v z => g (z + v)) (ν.prod G) :=
    Integrable.of_bound (hg.comp (measurable_snd.add measurable_fst)).aestronglyMeasurable C
      (Eventually.of_forall fun _ => hb _)
  have hi₂ : Integrable (Function.uncurry fun v z => g (z - v)) (ν.prod G) :=
    Integrable.of_bound (hg.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable C
      (Eventually.of_forall fun _ => hb _)
  have hi₀ : Integrable (fun _ => (√(2 * π))⁻¹ * m) ν := integrable_const _
  have h := integral_mono_ae (integrable_const (∫ z, g z ∂G))
    ((hi₀.add hi₁.integral_prod_left).add hi₂.integral_prod_left)
    (show ∀ᵐ v ∂ν, (∫ z, g z ∂G) ≤ (√(2 * π))⁻¹ * m + (∫ z, g (z + v) ∂G) +
      ∫ z, g (z - v) ∂G from
      (ae_restrict_mem measurableSet_Ioc).mono fun _ hv => shifted_bound hg hn hb hm hv)
  have h₁ (z : ℝ) : (∫ v, g (z + v) ∂ν) = m := by
    unfold ν
    rw [← intervalIntegral.integral_of_le hH.le,
      intervalIntegral.integral_comp_add_left, add_zero, hm]
  have h₂ (z : ℝ) : (∫ v, g (z - v) ∂ν) = m := by
    unfold ν
    rw [← intervalIntegral.integral_of_le hH.le,
      intervalIntegral.integral_comp_sub_left, sub_zero]
    simpa using hm (z - H)
  have he : ν.real univ = H := by
    simp [ν, Measure.real, Real.volume_Ioc, hH.le]
  rw [integral_add' (hi₀.add hi₁.integral_prod_left) hi₂.integral_prod_left,
    integral_add' hi₀ hi₁.integral_prod_left, integral_const, integral_const, he] at h
  simp only [Function.uncurry_apply_pair, smul_eq_mul] at h
  rw [integral_integral_swap hi₁, integral_integral_swap hi₂] at h
  simp only [h₁, h₂, integral_const, probReal_univ, one_smul] at h
  apply le_of_mul_le_mul_left _ hH
  rw [mul_add, mul_div_cancel₀ _ hH.ne']
  change H * (∫ z, g z ∂G) ≤ _
  linarith

/-- For positive order `N`, positive period `H` and any shift `x`,
the Gaussian integral of the upper approximation error is bounded
by the density maximum times `H/(2N)`, plus `1/N`. -/
theorem gaussian_error {N : ℕ} (hN : 0 < N) (hH : 0 < H) (x : ℝ) :
    (∫ z, upper N ((z - x) / H) - saw ((z - x) / H) ∂gaussianReal 0 1) ≤
      (√(2 * π))⁻¹ * (H / (2 * N)) + 1 / N := by
  obtain ⟨B, hB⟩ := bounded_upper N
  have hm : Measurable (fun z => (z - x) / H) := by fun_prop
  have hb (z : ℝ) : ‖upper N ((z - x) / H) - saw ((z - x) / H)‖ ≤ B + 1 / 2 :=
    (norm_sub_le ..).trans (add_le_add (hB _) (norm_saw_le _))
  refine (gaussian_period_bound hH
    (((continuous_upper N).measurable.comp hm).sub (measurable_saw.comp hm))
    (fun z => sub_nonneg.mpr (saw_le_upper hN _)) hb (error_integral N hH x)).trans ?_
  apply le_of_eq
  field_simp

end BerryEsseen.VanBeek
