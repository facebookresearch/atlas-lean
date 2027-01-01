/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.GaltonWatsonImmigrationCoalescence.GammaIntensity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Integration of the tilted family size moment

For a Poisson family measure with gamma jump intensity of positive shape `γ` and positive rate,
the expected sum of squared family shares is `1 / (γ + 1)`, independently of the rate.
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MeasureTheory Real Set Filter Topology

private theorem shifted_power {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (∫ t : ℝ in Ioi 0, (t + a) ^ (-d - 1)) = a ^ (-d) / d := by
  let F (t : ℝ) := (t + a) ^ (-d) / (-d)
  have hder (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) : HasDerivAt F ((x + a) ^ (-d - 1)) x := by
    have hx' : 0 < x + a := add_pos_of_nonneg_of_pos hx ha
    have h := (((hasDerivAt_id x).add_const a).rpow_const (p := -d) (Or.inl hx'.ne')).div_const (-d)
    simpa only [F, id_eq, one_mul, mul_div_cancel_left₀ _ (neg_ne_zero.mpr hd.ne')] using h
  have htop := (tendsto_rpow_neg_atTop hd).comp (tendsto_atTop_add_const_right _ a tendsto_id)
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa only [F, Function.comp_def, id_eq, zero_div] using htop.div_const (-d)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hder (integrableOn_add_rpow_Ioi_of_lt
    (by linarith) (by linarith)) hlim]
  simp [F, div_neg]

/-- Integral of the normalized gamma share kernel, independent of its rate. -/
public theorem ratio_kernel {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (∫ t : ℝ in Ioi 0, t * (((a + t) / a) ^ (-d) / (a + t) ^ 2)) = 1 / (d * (d + 1)) := by
  have h1 := shifted_power ha hd
  have hd' : 0 < d + 1 := by linarith
  have h2 := shifted_power ha hd'
  have aux {x : ℝ} (hx : 0 < x) : x ^ (-d - 1) = x ^ (-d) / x := by
    rw [rpow_sub hx, rpow_one]
  have aux' {x : ℝ} (hx : 0 < x) : x ^ (-(d + 1) - 1) = x ^ (-d - 1) / x := by
    rw [rpow_sub hx, rpow_one, neg_add, sub_eq_add_neg]
  have eqn (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : t * (((a + t) / a) ^ (-d) / (a + t) ^ 2) =
      ((t + a) ^ (-d - 1) - a * (t + a) ^ (-(d + 1) - 1)) / a ^ (-d) := by
    have ht' := add_pos ht ha
    rw [add_comm a t, div_rpow ht'.le ha.le, aux' ht', aux ht']
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi eqn, integral_div, integral_sub
    (integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith))
    ((integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith)).const_mul a),
    integral_const_mul, h1, h2, show -(d + 1) = -d - 1 by ring, aux ha]
  field_simp [(rpow_pos_of_pos ha (-d)).ne', ha.ne', hd.ne', hd'.ne']
  ring

private theorem kernel_one {b : ℝ} (hb : 0 ≤ b) :
    (∫ t : ℝ in Ioi 0, t * exp (-(t * b))) = 1 / b ^ 2 := by
  rcases eq_or_lt_of_le hb with rfl | hpos
  · simpa using setIntegral_Ioi_zero_rpow (1 : ℝ)
  · have hg := Real.Gamma_nat_eq_factorial 1
    norm_num at hg
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hpos
    norm_num [hg, div_pow] at h
    simpa only [mul_comm b, one_div] using h

/-- Evaluation from the tilted numerator, for any positive shape and intensity rate. No
almost sure comparison of `A` to `B²` is needed: integrability follows from the evaluated
Laplace integral. -/
public theorem ratio_of_tilted_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {A B : Ω → ℝ} (hA : Integrable A P) (hB : AEMeasurable B P)
    (hae : ∀ᵐ x ∂P, 0 ≤ A x) (hbe : ∀ᵐ x ∂P, 0 ≤ B x) {a d c : ℝ} (ha : 0 < a)
    (hd : 0 < d) (hc : 0 < c) (h : ∀ t : ℝ, 0 < t → (∫ x, exp (-(t * B x)) * A x ∂P) =
      ((a + t) / a) ^ (-d) * (c / (a + t) ^ 2)) :
    (∫ x, A x / B x ^ 2 ∂P) = c / (d * (d + 1)) := by
  let R := (volume : Measure ℝ).restrict (Ioi 0)
  let K (t : ℝ) (x : Ω) := t * (exp (-(t * B x)) * A x)
  have hval : (∫ t, ∫ x, K t x ∂P ∂R) = c / (d * (d + 1)) := by
    have he (t : ℝ) (ht : 0 < t) : (∫ x, K t x ∂P) = c * (t * (((a + t) / a) ^
      (-d) / (a + t) ^ 2)) := by
      rw [show (∫ x, K t x ∂P) = t * ∫ x, exp (-(t * B x)) * A x ∂P from
        integral_const_mul .., h t ht]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, ratio_kernel ha hd]
    ring
  have hI : Integrable (Function.uncurry K) (R.prod P) := by
    have hm : AEMeasurable (Function.uncurry K) (R.prod P) :=
      measurable_fst.aemeasurable.mul (((measurable_fst.aemeasurable.mul hB.comp_snd).neg.exp).mul
        hA.aemeasurable.comp_snd)
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    constructor
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      apply (hA.const_mul t).mono' (by dsimp [K]; fun_prop)
      filter_upwards [hae, hbe] with x hax hbx
      have hp := exp_pos (-(t * B x))
      have hle : exp (-(t * B x)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hbx))
      change ‖t * (exp (-(t * B x)) * A x)‖ ≤ t * A x
      rw [Real.norm_of_nonneg (mul_nonneg ht.le (mul_nonneg hp.le hax))]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hax hle) ht.le
    · have hint : Integrable (fun t => ∫ x, K t x ∂P) R := by
        by_contra hni
        exact (div_pos hc (mul_pos hd (by linarith))).ne' (hval.symm.trans (integral_undef hni))
      apply hint.congr
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      apply integral_congr_ae
      exact hae.mono fun x hx =>
        (Real.norm_of_nonneg (mul_nonneg ht.le (mul_nonneg (exp_pos _).le hx))).symm
  rw [integral_integral_swap hI] at hval
  refine Eq.trans (integral_congr_ae ?_) hval
  filter_upwards [hbe] with x hx
  change A x / B x ^ 2 = ∫ t : ℝ in Ioi 0, t * (exp (-(t * B x)) * A x)
  simp_rw [← mul_assoc, integral_mul_const, kernel_one hx]
  ring

/-- The expected squared-mass ratio for the Poisson family limit depends only on the
immigration ratio. -/
public theorem gamma_ratio_integral {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ}
    [IsProbabilityMeasure Q] {W : Θ → Measure ℝ} {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    (h : PoissonCountsOn Q W (gammaJumpIntensity (2 / s) γ) (Ioi 0)) :
    (∫ x, (∫ r : ℝ, r ^ 2 ∂W x) / (∫ r, r ∂W x) ^ 2 ∂Q) = 1 / (γ + 1) := by
  obtain ⟨hB, hbe, hA⟩ := family_mass_integrable h hs hγ.le
  have he := ratio_of_tilted_law Q hA hB.aemeasurable (ae_of_all _ fun x => integral_nonneg
    (μ := W x) (fun r : ℝ => sq_nonneg r)) hbe (div_pos (by norm_num : (0 : ℝ) < 2) hs) hγ hγ
    (fun t ht => family_mass_tilted_sq h hs hγ.le ht.le)
  rw [he]
  field_simp [hγ.ne']

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
