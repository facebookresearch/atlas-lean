/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.InducedResistanceDosing
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Singular arcs are not optimal

Under the hypotheses of `bangBang_before_criticalLine`, on a compact interval strictly below
the critical volume, at fixed `x₂ + α / (α + d) * x₁`, the rate of this drug-invariant
coordinate is strictly concave in `x₁`. An interior dose on a set of positive measure permits
two opposite perturbations of `x₁`. The reciprocal rate comparison shows that at least one
increases the elapsed time while the tumour volume remains admissible.

## References

J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.3, Eqs. (37)–(39), (49) and Theorem 14, and
Section 4.4, Theorem 16 and Eqs. (68)–(73).
-/

open Filter MeasureTheory Real Set
open Domains.Biology.CancerGenomics.InducedResistanceDosing
open scoped Topology

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.InducedResistanceDosingWanted

private theorem ae_deriv_primitive {f : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) :
    ∀ᵐ t ∂volume, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, f s) (f t) t := by
  have h (n : ℕ) := (hf (-(n : ℝ)) n).ae_hasDerivAt_integral
  filter_upwards [ae_all_iff.mpr h] with t ht
  obtain ⟨n, hn⟩ := exists_nat_gt |t|
  have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have htn := ht n
  rw [uIcc_of_le (show -(n : ℝ) ≤ n by linarith)] at htn
  exact htn ⟨by linarith [neg_abs_le t], (le_abs_self t).trans hn.le⟩ 0
    ⟨by linarith, hnn⟩

private theorem intervalIntegral_zero_of_eqOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, f t = 0) : ∫ s in a..b, f s = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => 0) hf, intervalIntegral.integral_zero]

private theorem bounded_intervalIntegrable {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ t, |f t| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne
    hf.aestronglyMeasurable (ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using hC t)

private theorem ac_exp {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => exp (f t)) a b := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨K, hK⟩ := (contDiff_exp.contDiffOn (s := Icc (-C) C) (n := 1)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval
    (fun t ht => abs_le.mp (by simpa [Real.norm_eq_abs] using hC t ht)) hf

/-- An integrating factor times a quadratic in a cumulative integral gives a nonnegative
perturbation with zero endpoints and forcing proportional to the unused dose margin. -/
private theorem exists_dose_perturbation {L m : ℝ → ℝ} {a b C M e η : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hLm : Measurable L) (hL : ∀ t, |L t| ≤ C)
    (hmm : Measurable m) (hm : ∀ t, m t ∈ Icc 0 M)
    (hm0 : ∀ t ∉ Ioo a b, m t = 0)
    (hmne : ¬ (∀ᵐ t ∂(volume.restrict (Ioc a b)), m t = 0))
    (he : 0 < e) (hη : 0 < η) :
    ∃ δ w : ℝ → ℝ, Continuous δ ∧ Measurable w ∧
      (∀ t, δ t ∈ Icc 0 e) ∧ (∀ t ∉ Ioo a b, δ t = 0) ∧
      (∃ t ∈ Ioo a b, 0 < δ t) ∧ (∀ t, |w t| ≤ η * m t) ∧
      (∀ t, 0 ≤ t → AbsolutelyContinuousOnInterval δ 0 t) ∧
      ∀ᵐ t, HasDerivAt δ (L t * δ t + w t) t := by
  have iL := bounded_intervalIntegrable hLm hL
  let A (t : ℝ) := ∫ s in (0 : ℝ)..t, L s
  have hAc : Continuous A := intervalIntegral.continuous_primitive iL 0
  let g (t : ℝ) := exp (-A t) * m t
  have ig (a d : ℝ) : IntervalIntegrable g volume a d :=
    (bounded_intervalIntegrable hmm (fun t => by
      rw [abs_of_nonneg (hm t).1]
      exact (hm t).2) a d).continuousOn_mul (by fun_prop)
  let H (t : ℝ) := ∫ s in (0 : ℝ)..t, g s
  let B := H b
  have hHc : Continuous H := intervalIntegral.continuous_primitive ig 0
  have hg0 (t : ℝ) : 0 ≤ g t := mul_nonneg (exp_pos _).le (hm t).1
  have hg_zero (t : ℝ) (ht : t ∉ Ioo a b) : g t = 0 := by simp [g, hm0 t ht]
  have hHmono : Monotone H := by
    intro a d had
    have h := intervalIntegral.integral_nonneg (μ := volume) (f := g) had (fun s _ => hg0 s)
    rw [← intervalIntegral.integral_interval_sub_left (ig 0 d) (ig 0 a)] at h
    exact sub_nonneg.mp h
  have hHleft (t : ℝ) (ht : t ≤ a) : H t = 0 := by
    apply intervalIntegral_zero_of_eqOn
    intro s hs
    exact hg_zero s fun h => not_lt_of_ge (hs.2.trans (max_le ha ht)) h.1
  have hHright (t : ℝ) (ht : b ≤ t) : H t = B := by
    have h : ∫ s in b..t, g s = 0 := by
      apply intervalIntegral_zero_of_eqOn
      rw [uIcc_of_le ht]
      exact fun s hs => hg_zero s (fun h => not_lt_of_ge hs.1 h.2)
    rw [← intervalIntegral.integral_interval_sub_left (ig 0 t) (ig 0 b)] at h
    exact sub_eq_zero.mp h
  have hB : 0 < B := by
    have hBint : B = ∫ t in a..b, g t := by
      rw [← intervalIntegral.integral_interval_sub_left (ig 0 b) (ig 0 a)]
      change H b = H b - H a
      rw [hHleft a le_rfl, sub_zero]
    have hnonneg : 0 ≤ B := hBint ▸ intervalIntegral.integral_nonneg hab.le (fun t _ => hg0 t)
    refine lt_of_le_of_ne hnonneg fun heq => hmne ?_
    have hz : ∫ t in Ioc a b, g t = 0 := by
      rw [← intervalIntegral.integral_of_le hab.le, ← hBint]
      exact heq.symm
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg0) (ig a b).1).mp hz
    filter_upwards [hae] with t ht
    exact (mul_eq_zero.mp ht).resolve_left (exp_pos _).ne'
  have hH (t : ℝ) : H t ∈ Icc 0 B := by
    constructor
    · rcases le_or_gt t a with ht | ht
      · rw [hHleft t ht]
      · simpa [hHleft a le_rfl] using hHmono ht.le
    · rcases le_or_gt t b with ht | ht
      · exact hHmono ht
      · rw [hHright t ht.le]
  let D (t : ℝ) := exp (A t) * (H t * (B - H t))
  have hDc : Continuous D := by fun_prop
  have hD0 (t : ℝ) (ht : t ∉ Ioo a b) : D t = 0 := by
    by_cases ht0 : t ≤ a
    · simp [D, hHleft t ht0]
    · have hbt : b ≤ t := le_of_not_gt fun h => ht ⟨lt_of_not_ge ht0, h⟩
      simp [D, hHright t hbt]
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc a b) hDc.continuousOn
  let c := min (e / (|N| + 1)) (η / B)
  have hc : 0 < c := lt_min (div_pos he (by positivity)) (div_pos hη hB)
  have hcN : c * (|N| + 1) ≤ e :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hcB : c * B ≤ η := (le_div_iff₀ hB).mp (min_le_right _ _)
  let δ (t : ℝ) := c * D t
  let w (t : ℝ) := c * (B - 2 * H t) * m t
  have hw : Measurable w := by unfold w; fun_prop
  refine ⟨δ, w, hDc.const_mul c, hw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hDn : 0 ≤ D t :=
      mul_nonneg (exp_pos _).le (mul_nonneg (hH t).1 (sub_nonneg.mpr (hH t).2))
    refine ⟨mul_nonneg hc.le hDn, ?_⟩
    by_cases ht : t ∈ Ioo a b
    · have hDt : D t ≤ N := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hDn] using hN t (Ioo_subset_Icc_self ht)
      have hbound : D t ≤ |N| + 1 := by linarith [le_abs_self N]
      exact (mul_le_mul_of_nonneg_left hbound hc.le).trans hcN
    · simp [δ, hD0 t ht, he.le]
  · intro t ht
    simp [δ, hD0 t ht]
  · obtain ⟨t, ht, hHt⟩ := intermediate_value_Icc hab.le hHc.continuousOn
      (show B / 2 ∈ Icc (H a) (H b) by rw [hHleft a le_rfl]; exact ⟨by linarith, by linarith⟩)
    have ht' : t ∈ Ioo a b := by
      refine ⟨lt_of_le_of_ne ht.1 (Ne.symm ?_), lt_of_le_of_ne ht.2 ?_⟩
      · intro h
        rw [h, hHleft a le_rfl] at hHt
        linarith
      · intro h
        change H t = B / 2 at hHt
        rw [h] at hHt
        change B = B / 2 at hHt
        linarith
    refine ⟨t, ht', ?_⟩
    change 0 < c * (exp (A t) * (H t * (B - H t)))
    change H t = B / 2 at hHt
    rw [hHt]
    exact mul_pos hc (mul_pos (exp_pos _) (mul_pos (by linarith) (by linarith)))
  · intro t
    rw [show w t = c * (B - 2 * H t) * m t from rfl, abs_mul, abs_mul,
      abs_of_pos hc, abs_of_nonneg (hm t).1]
    have h : |B - 2 * H t| ≤ B := abs_le.mpr ⟨by linarith [(hH t).2], by linarith [(hH t).1]⟩
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h hc.le).trans hcB) (hm t).1
  · intro t _
    have hAac := (iL 0 t).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hHac := (ig 0 t).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hBac : AbsolutelyContinuousOnInterval (fun _ => B) 0 t :=
      contDiffOn_const.absolutelyContinuousOnInterval
    exact ((ac_exp hAac).fun_mul (hHac.fun_mul (hBac.sub hHac))).const_mul c
  · filter_upwards [ae_deriv_primitive iL,
      ae_deriv_primitive ig] with t hdA hdH
    have ha : HasDerivAt A (L t) t := hdA
    have hh : HasDerivAt H (g t) t := hdH
    convert (ha.exp.mul (hh.mul (hh.const_sub B))).const_mul c using 1
    dsimp only [δ, D, w, g, Pi.mul_apply]
    have hexp : exp (A t) * exp (-A t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linear_combination -c * (B - 2 * H t) * m t * hexp

private noncomputable def fraction (P : Params) : ℝ :=
  P.α / (P.α + P.d)

private def tilt (q p : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - p) * z.1, z.2 + q * p * z.1)

private def growth (P : Params) (z : ℝ × ℝ) : ℝ :=
  1 - tumourVolume z - P.ε

private noncomputable def invariantRate (P : Params) (z : ℝ × ℝ) : ℝ :=
  (1 - tumourVolume z) * (fraction P * z.1 + P.pr * z.2) +
    P.ε * (1 - fraction P) * z.1

private noncomputable def rateSlope (P : Params) (z : ℝ × ℝ) : ℝ :=
  ((1 - tumourVolume z) * fraction P * (1 - P.pr) -
    (1 - fraction P) * (fraction P * z.1 + P.pr * z.2) +
    P.ε * (1 - fraction P)) * z.1

private noncomputable def rateCurvature (P : Params) (z : ℝ × ℝ) : ℝ :=
  (1 - fraction P) * fraction P * (1 - P.pr) * z.1 ^ 2

private theorem volume_tilt (P : Params) (z : ℝ × ℝ) (p : ℝ) :
    tumourVolume (tilt (fraction P) p z) = tumourVolume z - (1 - fraction P) * p * z.1 := by
  simp only [tumourVolume, tilt]
  ring

private theorem invariantRate_tilt (P : Params) (z : ℝ × ℝ) (p : ℝ) :
    invariantRate P (tilt (fraction P) p z) =
      invariantRate P z - rateSlope P z * p - rateCurvature P z * p ^ 2 := by
  simp only [invariantRate, rateSlope, rateCurvature, tumourVolume, tilt]
  ring

private theorem fraction_mul (P : Params) : fraction P * (P.α + P.d) = P.α :=
  div_mul_cancel₀ _ (by linarith [P.α_nonneg, P.d_pos])

private theorem invariantRate_eq (P : Params) (z : ℝ × ℝ) (u : ℝ) :
    fraction P * ((drift P z).1 + u * (doseField P z).1) +
      ((drift P z).2 + u * (doseField P z).2) = invariantRate P z := by
  simp only [drift, doseField, invariantRate, tumourVolume]
  linear_combination -u * z.1 * fraction_mul P

private noncomputable def clockRate (P : Params) (z : ℝ × ℝ) (p : ℝ) : ℝ :=
  invariantRate P z / invariantRate P (tilt (fraction P) p z)

private noncomputable def doseSlope (P : Params) (z : ℝ × ℝ) (u : ℝ) : ℝ :=
  (rateSlope P z * (growth P z - (P.α + P.d) * u) +
    invariantRate P z * (1 - fraction P) * z.1) / invariantRate P z

private noncomputable def doseRemainder (P : Params) (z : ℝ × ℝ) (u p : ℝ) : ℝ :=
  (doseSlope P z u * (rateSlope P z + rateCurvature P z * p - invariantRate P z) +
    (1 - p) * rateCurvature P z * (growth P z - (P.α + P.d) * u)) /
    invariantRate P (tilt (fraction P) p z)

private theorem dose_offset (P : Params) (z : ℝ × ℝ) (u p : ℝ)
    (hF : invariantRate P z ≠ 0) (hG : invariantRate P (tilt (fraction P) p z) ≠ 0) :
    doseSlope P z u * p + doseRemainder P z u p * p ^ 2 =
      (1 - p) * ((clockRate P z p - 1) * (growth P z - (P.α + P.d) * u) +
        clockRate P z p * (growth P (tilt (fraction P) p z) - growth P z)) := by
  simp only [doseRemainder, doseSlope, clockRate]
  have hg : growth P (tilt (fraction P) p z) - growth P z =
      (1 - fraction P) * p * z.1 := by
    simp only [growth, volume_tilt]
    ring
  rw [hg]
  have h := invariantRate_tilt P z p
  generalize invariantRate P (tilt (fraction P) p z) = G at h hG ⊢
  field_simp [hF, hG]
  rw [h]
  ring

private theorem rate₁_eq (P : Params) (z : ℝ × ℝ) (u : ℝ) :
    (drift P z).1 + u * (doseField P z).1 =
      z.1 * (growth P z - (P.α + P.d) * u) := by
  simp only [drift, doseField, growth, tumourVolume]
  ring

private theorem clockRate_ge_quadratic (P : Params) (z : ℝ × ℝ) (p : ℝ)
    (hF : 0 < invariantRate P z) (hG : 0 < invariantRate P (tilt (fraction P) p z)) :
    1 + (rateSlope P z * p + rateCurvature P z * p ^ 2) / invariantRate P z ≤
      clockRate P z p := by
  unfold clockRate
  let F := invariantRate P z
  let G := invariantRate P (tilt (fraction P) p z)
  have h := invariantRate_tilt P z p
  change G = F - rateSlope P z * p - rateCurvature P z * p ^ 2 at h
  change 1 + (rateSlope P z * p + rateCurvature P z * p ^ 2) / F ≤ F / G
  have hsub : rateSlope P z * p + rateCurvature P z * p ^ 2 = F - G := by linarith
  rw [hsub]
  apply (le_div_iff₀ hG).2
  have hF' : F ≠ 0 := hF.ne'
  have h' : (1 + (F - G) / F) * G * F ≤ F * F := by
    rw [mul_assoc, mul_comm G F, ← mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hF']
    nlinarith only [sq_nonneg (F - G)]
  exact le_of_mul_le_mul_right h' hF

private theorem symmetric_clock_gain {P : Params} {z : ℝ × ℝ} {J δ : ℝ}
    (hδ : 0 ≤ δ) (hJδ : |J * δ| ≤ 1 / 2)
    (hJ : |rateSlope P z| * |J| < rateCurvature P z)
    (hF : 0 < invariantRate P z)
    (hG₁ : 0 < invariantRate P (tilt (fraction P) (δ / (1 + J * δ)) z))
    (hG₂ : 0 < invariantRate P (tilt (fraction P) (-δ / (1 - J * δ)) z)) :
    let p₁ := δ / (1 + J * δ)
    let p₂ := -δ / (1 - J * δ)
    2 ≤ clockRate P z p₁ + clockRate P z p₂ ∧
      (0 < δ → 2 < clockRate P z p₁ + clockRate P z p₂) := by
  dsimp only
  let p₁ := δ / (1 + J * δ)
  let p₂ := -δ / (1 - J * δ)
  have hD₁ : 0 < 1 + J * δ := by linarith [(abs_le.mp hJδ).1]
  have hD₂ : 0 < 1 - J * δ := by linarith [(abs_le.mp hJδ).2]
  have hp₁ : 0 ≤ p₁ := div_nonneg hδ hD₁.le
  have hp₂ : p₂ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) hD₂.le
  have hp : p₁ + p₂ = 2 * J * (p₁ * p₂) := by
    have h₁ : p₁ * (1 + J * δ) = δ := div_mul_cancel₀ _ hD₁.ne'
    have h₂ : p₂ * (1 - J * δ) = -δ := div_mul_cancel₀ _ hD₂.ne'
    have h₃ : δ * (p₂ - p₁) = 2 * (p₁ * p₂) := by
      linear_combination -p₂ * h₁ - p₁ * h₂
    linear_combination h₁ + h₂ + J * h₃
  have hbound : |p₁ + p₂| ≤ |J| * (p₁ ^ 2 + p₂ ^ 2) := by
    rw [hp, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hp₁, abs_of_nonpos hp₂]
    have h := mul_le_mul_of_nonneg_left
      (show 2 * (p₁ * -p₂) ≤ p₁ ^ 2 + p₂ ^ 2 by nlinarith [sq_nonneg (p₁ + p₂)])
      (abs_nonneg J)
    nlinarith only [h]
  have hlin : -(|rateSlope P z| * |J|) * (p₁ ^ 2 + p₂ ^ 2) ≤ rateSlope P z * (p₁ + p₂) := by
    have h := (mul_le_mul_of_nonneg_left hbound (abs_nonneg (rateSlope P z)))
    rw [← abs_mul, ← mul_assoc] at h
    linarith [(abs_le.mp h).1]
  have hsum : 0 ≤ p₁ ^ 2 + p₂ ^ 2 := by positivity
  have hquad : 0 ≤ rateSlope P z * (p₁ + p₂) + rateCurvature P z * (p₁ ^ 2 + p₂ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hJ.le hsum
    linarith
  have h₁ := clockRate_ge_quadratic P z p₁ hF hG₁
  have h₂ := clockRate_ge_quadratic P z p₂ hF hG₂
  have join :
      2 + (rateSlope P z * (p₁ + p₂) + rateCurvature P z * (p₁ ^ 2 + p₂ ^ 2)) /
          invariantRate P z ≤ clockRate P z p₁ + clockRate P z p₂ := by
    rw [mul_add, mul_add, ← add_add_add_comm, add_div]
    linarith only [h₁, h₂]
  refine ⟨by linarith [div_nonneg hquad hF.le], fun hpos => ?_⟩
  have hsum' : 0 < p₁ ^ 2 + p₂ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (div_pos hpos hD₁)) (sq_nonneg _)
  have hstrict := mul_lt_mul_of_pos_right hJ hsum'
  have hquad' : 0 < rateSlope P z * (p₁ + p₂) + rateCurvature P z * (p₁ ^ 2 + p₂ ^ 2) := by
    linarith
  linarith [div_pos hquad' hF]

private theorem exists_clock_bounds {P : Params} (hq : fraction P ∈ Ioo 0 1) (hpr : 0 < P.pr)
    {s : Set (ℝ × ℝ)} (hs : IsCompact s) (hne : s.Nonempty)
    (hstate : ∀ z ∈ s, 0 < z.1 ∧ 0 ≤ z.2 ∧ tumourVolume z < P.Vc) :
    ∃ e j K : ℝ, 0 < e ∧ e ≤ 1 / 2 ∧ 0 < j ∧ j ≤ 1 / 2 ∧ 1 ≤ K ∧ K * j ≤ 1 ∧
      (∀ z ∈ s, 0 < invariantRate P z ∧ |rateSlope P z| * j < rateCurvature P z) ∧
      ∀ z ∈ s, ∀ u ∈ Icc 0 P.M, ∀ p, |p| ≤ e →
        0 < invariantRate P (tilt (fraction P) p z) ∧
        1 / 2 ≤ clockRate P z p ∧ tumourVolume (tilt (fraction P) p z) ≤ P.Vc ∧
        |doseSlope P z u| ≤ K ∧ |doseRemainder P z u p| ≤ K := by
  have hv : Continuous tumourVolume := by unfold tumourVolume; fun_prop
  have hF : Continuous (invariantRate P) := by unfold invariantRate; fun_prop
  have hD : Continuous (rateSlope P) := by unfold rateSlope; fun_prop
  have hE : Continuous (rateCurvature P) := by unfold rateCurvature; fun_prop
  obtain ⟨zF, hzF, hminF⟩ := hs.exists_isMinOn hne hF.continuousOn
  obtain ⟨zE, hzE, hminE⟩ := hs.exists_isMinOn hne hE.continuousOn
  obtain ⟨zV, hzV, hmaxV⟩ := hs.exists_isMaxOn hne hv.continuousOn
  obtain ⟨D, hDmax⟩ := hs.exists_bound_of_continuousOn hD.continuousOn
  obtain ⟨E, hEmax⟩ := hs.exists_bound_of_continuousOn hE.continuousOn
  have firstPos (z : ℝ × ℝ) (hz : z ∈ s) : 0 < invariantRate P z := by
    obtain ⟨hz₁, hz₂, hzV⟩ := hstate z hz
    have h₁ : 0 < 1 - tumourVolume z := by linarith [P.Vc_lt, P.ε_nonneg]
    have h₂ : 0 < fraction P * z.1 + P.pr * z.2 :=
      add_pos_of_pos_of_nonneg (mul_pos hq.1 hz₁) (mul_nonneg hpr.le hz₂)
    exact add_pos_of_pos_of_nonneg (mul_pos h₁ h₂)
      (mul_nonneg (mul_nonneg P.ε_nonneg (sub_nonneg.mpr hq.2.le)) hz₁.le)
  let F := invariantRate P zF
  let Q := rateCurvature P zE
  let margin := P.Vc - tumourVolume zV
  let N := |D| + |E| + 1
  have hF0 : 0 < F := firstPos zF hzF
  have hQ : 0 < Q := by
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hq.2) hq.1) (sub_pos.mpr P.pr_lt_one))
      (sq_pos_of_pos (hstate zE hzE).1)
  have hmargin : 0 < margin := sub_pos.mpr (hstate zV hzV).2.2
  have hN : 0 < N := by dsimp [N]; positivity
  let e := min (1 / 2) (min (F / (2 * N)) (margin / 2))
  have he : 0 < e := lt_min (by norm_num)
    (lt_min (div_pos hF0 (by positivity)) (by positivity))
  have heHalf : e ≤ 1 / 2 := min_le_left _ _
  have heF : e ≤ F / (2 * N) := (min_le_right _ _).trans (min_le_left _ _)
  have hem : e ≤ margin / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall (z : ℝ × ℝ) (hz : z ∈ s) (p : ℝ) (hp : |p| ≤ e) :
      0 < invariantRate P (tilt (fraction P) p z) ∧
      1 / 2 ≤ clockRate P z p ∧ tumourVolume (tilt (fraction P) p z) ≤ P.Vc := by
    have hFD : F ≤ invariantRate P z := hminF hz
    have hD' : |rateSlope P z| ≤ |D| :=
      (by simpa only [Real.norm_eq_abs] using hDmax z hz : |rateSlope P z| ≤ D).trans
        (le_abs_self D)
    have hE' : |rateCurvature P z| ≤ |E| :=
      (by simpa only [Real.norm_eq_abs] using hEmax z hz : |rateCurvature P z| ≤ E).trans
        (le_abs_self E)
    have hp₁ : |p| ≤ 1 := by linarith
    have hdiff : |rateSlope P z * p + rateCurvature P z * p ^ 2| ≤ F / 2 := by
      calc
        _ ≤ |rateSlope P z * p| + |rateCurvature P z * p ^ 2| := abs_add_le _ _
        _ = |rateSlope P z| * |p| + |rateCurvature P z| * |p| ^ 2 := by
          rw [abs_mul, abs_mul, abs_pow]
        _ ≤ |D| * |p| + |E| * (|p| * 1) := by
          gcongr
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left hp₁ (abs_nonneg p)
        _ ≤ N * e := by
          calc
            _ ≤ |D| * e + |E| * e := by rw [mul_one]; gcongr
            _ ≤ _ := by dsimp [N]; nlinarith only [he.le]
        _ ≤ F / 2 := by
          have := (le_div_iff₀ (show 0 < 2 * N by positivity)).mp heF
          linarith
    have hGb : invariantRate P z - F / 2 ≤ invariantRate P (tilt (fraction P) p z) ∧
        invariantRate P (tilt (fraction P) p z) ≤ invariantRate P z + F / 2 := by
      rw [invariantRate_tilt]
      obtain ⟨hl, hu⟩ := abs_le.mp hdiff
      constructor <;> linarith
    have hG : 0 < invariantRate P (tilt (fraction P) p z) := by linarith [hGb.1]
    refine ⟨hG, (le_div_iff₀ hG).2 (by linarith [hGb.2]), ?_⟩
    obtain ⟨hz₁, hz₂, hzV⟩ := hstate z hz
    have hz₁' : z.1 ≤ 1 := by
      have := P.Vc_lt
      dsimp [tumourVolume] at hzV
      linarith [P.ε_nonneg]
    have hcoef : 0 ≤ (1 - fraction P) * z.1 :=
      mul_nonneg (sub_nonneg.mpr hq.2.le) hz₁.le
    have hcoef' : (1 - fraction P) * z.1 ≤ 1 :=
      (mul_le_of_le_one_left hz₁.le (by linarith [hq.1])).trans hz₁'
    have hΔ : -(1 - fraction P) * p * z.1 ≤ e := by
      calc
        _ = ((1 - fraction P) * z.1) * -p := by ring
        _ ≤ ((1 - fraction P) * z.1) * e := by
          exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hp).1]) hcoef
        _ ≤ 1 * e := mul_le_mul_of_nonneg_right hcoef' he.le
        _ = e := one_mul _
    rw [volume_tilt]
    have hmax : tumourVolume z ≤ tumourVolume zV := hmaxV hz
    dsimp [margin] at hem
    linarith
  have hcoeff (y : (ℝ × ℝ) × ℝ × ℝ)
      (hy : y ∈ s ×ˢ (Icc 0 P.M ×ˢ Icc (-e) e)) :
      0 < invariantRate P (tilt (fraction P) y.2.2 y.1) :=
    (hsmall y.1 hy.1 _ (abs_le.mpr hy.2.2)).1
  let s' := s ×ˢ (Icc 0 P.M ×ˢ Icc (-e) e)
  have hs' : IsCompact s' := hs.prod (isCompact_Icc.prod isCompact_Icc)
  have hL : ContinuousOn (fun y : (ℝ × ℝ) × ℝ × ℝ => doseSlope P y.1 y.2.1) s' := by
    unfold doseSlope growth
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun y hy => (firstPos y.1 hy.1).ne'
  have hB : ContinuousOn (fun y : (ℝ × ℝ) × ℝ × ℝ => doseRemainder P y.1 y.2.1 y.2.2) s' := by
    unfold doseRemainder growth
    apply ContinuousOn.div _ _ (fun y hy => (hcoeff y hy).ne')
    · fun_prop
    · have ht : Continuous (fun y : (ℝ × ℝ) × ℝ × ℝ => tilt (fraction P) y.2.2 y.1) := by
        unfold tilt
        fun_prop
      exact (hF.comp ht).continuousOn
  obtain ⟨NL, hNL⟩ := hs'.exists_bound_of_continuousOn hL
  obtain ⟨NB, hNB⟩ := hs'.exists_bound_of_continuousOn hB
  let K := |NL| + |NB| + 1
  have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg NL, abs_nonneg NB]
  let j := min (1 / 2) (min (1 / K) (Q / (2 * (|D| + 1))))
  have hj : 0 < j := lt_min (by norm_num)
    (lt_min (by positivity) (div_pos hQ (by positivity)))
  have hjK : j ≤ 1 / K := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨e, j, K, he, heHalf, hj, min_le_left _ _, hK, ?_, ?_, ?_⟩
  · simpa only [mul_comm, one_mul] using (le_div_iff₀ (by linarith : 0 < K)).mp hjK
  · intro z hz
    refine ⟨firstPos z hz, ?_⟩
    have hDj : |rateSlope P z| ≤ |D| :=
      (by simpa only [Real.norm_eq_abs] using hDmax z hz : |rateSlope P z| ≤ D).trans
        (le_abs_self D)
    have hj' : j ≤ Q / (2 * (|D| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hh := (le_div_iff₀ (by positivity)).mp hj'
    have hQ' : Q ≤ rateCurvature P z := hminE hz
    have hm := mul_le_mul_of_nonneg_right hDj hj.le
    nlinarith only [hh, hQ', hm, hQ, hj.le]
  · intro z hz u hu p hp
    obtain ⟨h₁, h₂, h₃⟩ := hsmall z hz p hp
    have hy : (z, u, p) ∈ s' := ⟨hz, hu, abs_le.mp hp⟩
    have h₄ : |doseSlope P z u| ≤ NL := by simpa only [Real.norm_eq_abs] using hNL _ hy
    have h₅ : |doseRemainder P z u p| ≤ NB := by simpa only [Real.norm_eq_abs] using hNB _ hy
    exact ⟨h₁, h₂, h₃, by dsimp [K]; linarith [le_abs_self NL, abs_nonneg NB],
      by dsimp [K]; linarith [le_abs_self NB, abs_nonneg NL]⟩

private theorem corrected_dose_mem {k M K p R u B J L w : ℝ}
    (hk : 0 < k) (hM : 0 < M) (hK : 1 ≤ K) (hu : u ∈ Icc 0 M)
    (hp : |p| ≤ 1 / 2) (hp' : |p| ≤ k * M / (128 * K))
    (hR : 1 / 2 ≤ R) (hB : |B| ≤ K) (hLJ : |L * J| ≤ 1)
    (hw : |w| ≤ k / 32 * min u (M - u)) :
    u + ((B - (if u ≤ M / 2 then -2 * K else 2 * K) - L * J) * p ^ 2 + w) /
      (k * R * (1 - p)) ∈ Icc 0 M := by
  have hd : k / 4 ≤ k * R * (1 - p) := by
    have h : (1 / 2 : ℝ) * (1 / 2) ≤ R * (1 - p) := by
      gcongr
      linarith [(abs_le.mp hp).2]
    nlinarith only [mul_le_mul_of_nonneg_left h hk.le]
  have hd' : 0 < k * R * (1 - p) := by linarith
  have hm₁ := min_le_left u (M - u)
  have hm₂ := min_le_right u (M - u)
  have hmp : |w| ≤ k * M / 64 := by
    have hm : min u (M - u) ≤ M / 2 := by linarith
    have h := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ k / 32)
    linarith
  have hpp : 4 * K * p ^ 2 ≤ k * M / 32 := by
    have h₁ : p ^ 2 ≤ |p| := by
      rw [← sq_abs, pow_two]
      exact mul_le_of_le_one_right (abs_nonneg p) (by linarith)
    have h₂ := (le_div_iff₀ (by positivity : 0 < 128 * K)).mp hp'
    have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4 * K)
    nlinarith only [h₂, h₃]
  have h₁ := abs_le.mp hB
  have h₂ := abs_le.mp hLJ
  have h₃ := abs_le.mp hw
  have h₄ := abs_le.mp hmp
  have hwu : -(k / 32 * u) ≤ w := by
    have := mul_le_mul_of_nonneg_left hm₁ (by positivity : 0 ≤ k / 32)
    linarith
  have hwM : w ≤ k / 32 * (M - u) :=
    h₃.2.trans (mul_le_mul_of_nonneg_left hm₂ (by positivity))
  let N := (B - (if u ≤ M / 2 then -2 * K else 2 * K) - L * J) * p ^ 2 + w
  suffices h : -u * (k * R * (1 - p)) ≤ N ∧ N ≤ (M - u) * (k * R * (1 - p)) by
    exact ⟨by linarith [(le_div_iff₀ hd').2 h.1], by linarith [(div_le_iff₀ hd').2 h.2]⟩
  dsimp only [N]
  split_ifs with hhalf
  · constructor
    · have hcomp : 0 ≤ B - -2 * K - L * J := by linarith
      have hh := mul_nonneg hcomp (sq_nonneg p)
      have := mul_le_mul_of_nonneg_left hd hu.1
      nlinarith only [hh, hwu, this, mul_nonneg hk.le hu.1]
    · have hcomp : B - -2 * K - L * J ≤ 4 * K := by linarith
      have hh := mul_le_mul_of_nonneg_right hcomp (sq_nonneg p)
      have hden := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hu.2)
      have hhalf' := mul_le_mul_of_nonneg_left (show M / 2 ≤ M - u by linarith) hk.le
      nlinarith only [hh, hpp, h₄.2, hden, hhalf', mul_nonneg hk.le hM.le]
  · constructor
    · have hcomp : -(4 * K) ≤ B - 2 * K - L * J := by linarith
      have hh := mul_le_mul_of_nonneg_right hcomp (sq_nonneg p)
      have hden := mul_le_mul_of_nonneg_left hd hu.1
      have hhalf' := mul_le_mul_of_nonneg_left (show M / 2 ≤ u by linarith) hk.le
      nlinarith only [hh, hpp, h₄.1, hden, hhalf', mul_nonneg hk.le hM.le]
    · have hcomp : B - 2 * K - L * J ≤ 0 := by linarith
      have hh := mul_nonpos_of_nonpos_of_nonneg hcomp (sq_nonneg p)
      have := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hu.2)
      nlinarith only [hh, hwM, this, mul_nonneg hk.le (sub_nonneg.mpr hu.2)]

private def firstRate (P : Params) (z : ℝ × ℝ) (u : ℝ) : ℝ :=
  (drift P z).1 + u * (doseField P z).1

private def secondRate (P : Params) (z : ℝ × ℝ) (u : ℝ) : ℝ :=
  (drift P z).2 + u * (doseField P z).2

private theorem ac_and_deriv_of_integral {f g : ℝ → ℝ}
    (hg : ∀ a b, IntervalIntegrable g volume a b)
    (hf : ∀ t, 0 ≤ t → f t = f 0 + ∫ s in (0 : ℝ)..t, g s) :
    (∀ t, 0 ≤ t → AbsolutelyContinuousOnInterval f 0 t) ∧
      ∀ᵐ t, 0 < t → HasDerivAt f (g t) t := by
  constructor
  · intro t ht
    have h := (hg 0 t).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hconst : AbsolutelyContinuousOnInterval (fun _ => f 0) 0 t :=
      contDiffOn_const.absolutelyContinuousOnInterval
    apply (hconst.fun_add h).congr
    rw [uIcc_of_le ht]
    exact fun t ht => (hf t ht.1).symm
  · filter_upwards [ae_deriv_primitive hg] with t hd ht
    apply (hd.const_add (f 0)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hf s (le_of_lt hs)

private theorem ac_inv {f : ℝ → ℝ} {t : ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 t) (hb : ∀ s, f s ∈ Icc (1 / 2) (3 / 2)) :
    AbsolutelyContinuousOnInterval (fun s => (f s)⁻¹) 0 t := by
  have hc : ContDiffOn ℝ 1 (Inv.inv : ℝ → ℝ) (Icc (1 / 2) (3 / 2)) :=
    (contDiffOn_inv ℝ).mono (fun x hx => by
      simpa using (show x ≠ 0 from ne_of_gt (by linarith [hx.1])))
  obtain ⟨C, hC⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  exact hC.comp_absolutelyContinuousOnInterval (fun s _ => hb s) hf

private theorem integral_eq_of_ae_deriv {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : AbsolutelyContinuousOnInterval f 0 t) (hg : ∀ᵐ s, 0 < s → HasDerivAt f (g s) s) :
    f t = f 0 + ∫ s in (0 : ℝ)..t, g s := by
  have heq : (∫ s in (0 : ℝ)..t, deriv f s) = ∫ s in (0 : ℝ)..t, g s := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht]
    filter_upwards [hg] with s hs hs'
    exact (hs hs'.1).deriv
  rw [← heq, hf.integral_deriv_eq_sub]
  ring

private theorem exists_time_change {R : ℝ → ℝ} (hc : Continuous R)
    (hR : ∀ t, 1 / 2 ≤ R t) :
    ∃ τ : ℝ ≃o ℝ, (∀ t, τ t = ∫ s in (0 : ℝ)..t, R s) ∧
      ∀ t, HasDerivAt τ (R t) t := by
  let τ (t : ℝ) := ∫ s in (0 : ℝ)..t, R s
  have hτ : Continuous τ :=
    intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0
  have hd (t : ℝ) : HasDerivAt τ (R t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hg (a b : ℝ) (hab : a ≤ b) : (b - a) / 2 ≤ τ b - τ a := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => (1 / 2 : ℝ)) hab
      intervalIntegrable_const (hc.intervalIntegrable a b) (fun t _ => hR t)
    rw [← intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 b)
      (hc.intervalIntegrable 0 a)] at h
    simpa [τ, intervalIntegral.integral_const, div_eq_mul_inv, mul_comm] using h
  have hzero : τ 0 = 0 := by simp [τ]
  have hmono : StrictMono τ := fun a b hab => by linarith [hg a b hab.le]
  have hsurj : Function.Surjective τ := by
    intro r
    let a := min 0 (2 * r)
    let b := max 0 (2 * r)
    have ha : a ≤ 0 := min_le_left _ _
    have hb : 0 ≤ b := le_max_left _ _
    have hr : r ∈ Icc (τ a) (τ b) :=
      ⟨by linarith [hg a 0 ha, min_le_right (0 : ℝ) (2 * r)],
        by linarith [hg 0 b hb, le_max_right (0 : ℝ) (2 * r)]⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (ha.trans hb) hτ.continuousOn hr
    exact ⟨t, ht⟩
  exact ⟨hmono.orderIsoOfSurjective τ hsurj, fun _ => rfl, hd⟩

private theorem reparam_integral {τ : ℝ ≃o ℝ} {R : ℝ → ℝ}
    (hτ0 : τ 0 = 0) (hd : ∀ t, HasDerivAt τ (R t) t) {f : ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..τ t, f s) = ∫ s in (0 : ℝ)..t, R s * f (τ s) := by
  have ht' : 0 ≤ τ t := hτ0 ▸ τ.monotone ht
  rw [intervalIntegral.integral_of_le ht', intervalIntegral.integral_of_le ht,
    ← show τ '' Ioc 0 t = Ioc 0 (τ t) by rw [τ.image_Ioc, hτ0]]
  exact integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioc
    (fun t _ => (hd t).hasDerivWithinAt) (τ.monotone.monotoneOn _) f

private theorem exists_short_interval {f : ℝ → ℝ} {b ℓ : ℝ} (hℓ : 0 < ℓ)
    (hf : ¬ ∀ᵐ t ∂(volume.restrict (Ioo 0 b)), f t = 0) :
    ∃ a d : ℝ, 0 ≤ a ∧ a < d ∧ d < b ∧ d - a < ℓ ∧
      ¬ ∀ᵐ t ∂(volume.restrict (Ioo a d)), f t = 0 := by
  by_contra! h
  have H (q r : ℚ) : ∀ᵐ t ∂volume,
      0 ≤ (q : ℝ) → (q : ℝ) < (r : ℝ) → (r : ℝ) < b → (r : ℝ) - (q : ℝ) < ℓ →
      t ∈ Ioo (q : ℝ) (r : ℝ) → f t = 0 := by
    by_cases hqr : 0 ≤ (q : ℝ) ∧ (q : ℝ) < (r : ℝ) ∧ (r : ℝ) < b ∧ (r : ℝ) - (q : ℝ) < ℓ
    · have := (ae_restrict_iff' measurableSet_Ioo).mp
        (h (q : ℝ) (r : ℝ) hqr.1 hqr.2.1 hqr.2.2.1 hqr.2.2.2)
      filter_upwards [this] with t ht _ _ _ _
      exact ht
    · exact ae_of_all _ fun t hq hr hrb hlen _ => (hqr ⟨hq, hr, hrb, hlen⟩).elim
  apply hf
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_all_iff.mpr (fun q => ae_all_iff.mpr (H q))] with t ht htb
  obtain ⟨q, hq, hqt⟩ := exists_rat_btwn (show max 0 (t - ℓ / 2) < t by
    exact max_lt htb.1 (by linarith))
  obtain ⟨r, htr, hr⟩ := exists_rat_btwn (show t < min b (t + ℓ / 2) by
    exact lt_min htb.2 (by linarith))
  have hq₀ := (le_max_left (0 : ℝ) (t - ℓ / 2)).trans hq.le
  have hq' := (le_max_right (0 : ℝ) (t - ℓ / 2)).trans hq.le
  have hr' := hr.trans_le (min_le_right b (t + ℓ / 2))
  exact ht q r hq₀ (hqt.trans htr) (hr.trans_le (min_le_left _ _)) (by linarith) ⟨hqt, htr⟩

private theorem bounded_primitive_of_support {f : ℝ → ℝ} {a b K : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (h0 : ∀ t ∉ Ioo a b, f t = 0) (hf : ∀ t, |f t| ≤ K)
    (hi : ∀ a b, IntervalIntegrable f volume a b) (t : ℝ) :
    |∫ s in (0 : ℝ)..t, f s| ≤ K * (b - a) := by
  have hK : 0 ≤ K := (abs_nonneg (f t)).trans (hf t)
  have hz (s d : ℝ) (h : ∀ τ ∈ uIcc s d, τ ∉ Ioo a b) : ∫ τ in s..d, f τ = 0 :=
    intervalIntegral_zero_of_eqOn fun τ hτ => h0 τ (h τ hτ)
  have hleft (s : ℝ) (hs : s ≤ a) : ∫ τ in (0 : ℝ)..s, f τ = 0 :=
    hz 0 s fun τ hτ hτ' => not_lt_of_ge (hτ.2.trans (max_le ha hs)) hτ'.1
  rcases le_or_gt t a with ht | ht
  · simp [hleft t ht, mul_nonneg hK (sub_nonneg.mpr hab)]
  let d := min t b
  have had : a ≤ d := le_min ht.le hab
  have hdb : d ≤ b := min_le_right _ _
  have hdt : d ≤ t := min_le_left _ _
  have htail : ∫ τ in d..t, f τ = 0 := by
    rcases le_or_gt t b with h | h
    · simp [d, min_eq_left h]
    · apply hz
      rw [uIcc_of_le hdt, show d = b from min_eq_right h.le]
      exact fun τ hτ hτ' => not_lt_of_ge hτ.1 hτ'.2
  have heq : (∫ τ in (0 : ℝ)..t, f τ) = ∫ τ in a..d, f τ := by
    rw [← intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 d)] at htail
    rw [← intervalIntegral.integral_interval_sub_left (hi 0 d) (hi 0 a), hleft a le_rfl, sub_zero]
    linarith
  rw [heq, ← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun τ _ => by simpa [Real.norm_eq_abs] using hf τ)).trans (by
      rw [abs_of_nonneg (sub_nonneg.mpr had)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hdb a) hK)

private theorem tilt_trajectory {P : Params} {x X : ℝ → ℝ × ℝ} {u v p p' R : ℝ → ℝ}
    (hu : IsAdmissible P u) (hx : IsTrajectory P u x)
    (hX : Continuous X) (hXX : EqOn X x (Ici 0))
    (hp : Continuous p)
    (hpa : ∀ t, 0 ≤ t → AbsolutelyContinuousOnInterval p 0 t)
    (hpd : ∀ᵐ t, HasDerivAt p (p' t) t)
    (hR : ∀ t, 0 ≤ t →
      R t * invariantRate P (tilt (fraction P) (p t) (X t)) = invariantRate P (X t))
    (hbalance : ∀ t, 0 ≤ t →
      (P.α + P.d) * R t * (1 - p t) * (v t - u t) =
        p' t + (1 - p t) * ((R t - 1) * (growth P (X t) - (P.α + P.d) * u t) +
          R t * (growth P (tilt (fraction P) (p t) (X t)) - growth P (X t))))
    {τ : ℝ ≃o ℝ} (hτ0 : τ 0 = 0) (hτ : ∀ t, HasDerivAt τ (R t) t) :
    IsTrajectory P (v ∘ τ.symm) (fun t => tilt (fraction P) (p (τ.symm t)) (X (τ.symm t))) := by
  have hi := bounded_intervalIntegrable hu.measurable (C := P.M) (fun t => by
    rw [abs_of_nonneg (hu.mem_Icc t).1]
    exact (hu.mem_Icc t).2)
  have hif (a b : ℝ) : IntervalIntegrable (fun t => firstRate P (X t) (u t)) volume a b := by
    unfold firstRate
    refine (ContinuousOn.intervalIntegrable ?_).add ((hi a b).mul_continuousOn ?_)
    · unfold drift
      fun_prop
    · unfold doseField
      fun_prop
  have his (a b : ℝ) : IntervalIntegrable (fun t => secondRate P (X t) (u t)) volume a b := by
    unfold secondRate
    refine (ContinuousOn.intervalIntegrable ?_).add ((hi a b).mul_continuousOn ?_)
    · unfold drift
      fun_prop
    · unfold doseField
      fun_prop
  have hf (t : ℝ) (ht : 0 ≤ t) :
      (X t).1 = (X 0).1 + ∫ s in (0 : ℝ)..t, firstRate P (X s) (u s) := by
    rw [hXX ht, hXX le_rfl, hx.fst_eq t ht]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    exact fun s hs => congrArg (fun z => firstRate P z (u s)) (hXX hs.1).symm
  have hs (t : ℝ) (ht : 0 ≤ t) :
      (X t).2 = (X 0).2 + ∫ s in (0 : ℝ)..t, secondRate P (X s) (u s) := by
    rw [hXX ht, hXX le_rfl, hx.snd_eq t ht]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    exact fun s hs => congrArg (fun z => secondRate P z (u s)) (hXX hs.1).symm
  obtain ⟨haf, hdf⟩ := ac_and_deriv_of_integral hif hf
  obtain ⟨has, hds⟩ := ac_and_deriv_of_integral his hs
  let Y (t : ℝ) := tilt (fraction P) (p t) (X t)
  have hYc : Continuous Y := by unfold Y tilt; fun_prop
  have haY₁ (t : ℝ) (ht : 0 ≤ t) : AbsolutelyContinuousOnInterval (fun t => (Y t).1) 0 t := by
    have hconst : AbsolutelyContinuousOnInterval (fun _ => (1 : ℝ)) 0 t :=
      contDiffOn_const.absolutelyContinuousOnInterval
    exact (hconst.fun_sub (hpa t ht)).fun_mul (haf t ht)
  have haY₂ (t : ℝ) (ht : 0 ≤ t) : AbsolutelyContinuousOnInterval (fun t => (Y t).2) 0 t :=
    (has t ht).fun_add (((hpa t ht).const_mul _).fun_mul (haf t ht))
  have hdY : ∀ᵐ t, 0 < t →
      HasDerivAt (fun t => (Y t).1) (R t * firstRate P (Y t) (v t)) t ∧
      HasDerivAt (fun t => (Y t).2) (R t * secondRate P (Y t) (v t)) t := by
    filter_upwards [hdf, hds, hpd] with t hft hst hpt ht
    have h1 := hft ht
    have h2 := hst ht
    have e1 : (1 - p t) * firstRate P (X t) (u t) - p' t * (X t).1 =
        R t * firstRate P (Y t) (v t) := by
      have h := hbalance t ht.le
      change _ = _ + (1 - p t) * ((R t - 1) *
        (growth P (X t) - (P.α + P.d) * u t) + R t * (growth P (Y t) - growth P (X t))) at h
      unfold firstRate
      rw [rate₁_eq, rate₁_eq]
      have hy : (Y t).1 = (1 - p t) * (X t).1 := rfl
      rw [hy]
      linear_combination (X t).1 * h
    have e2 : secondRate P (X t) (u t) +
        (fraction P * p' t * (X t).1 + fraction P * p t * firstRate P (X t) (u t)) =
        R t * secondRate P (Y t) (v t) := by
      have h₁ : fraction P * firstRate P (X t) (u t) + secondRate P (X t) (u t) =
          invariantRate P (X t) := invariantRate_eq P (X t) (u t)
      have h₂ : fraction P * firstRate P (Y t) (v t) + secondRate P (Y t) (v t) =
          invariantRate P (Y t) := invariantRate_eq P (Y t) (v t)
      have h₃ : R t * invariantRate P (Y t) = invariantRate P (X t) := hR t ht.le
      linear_combination h₁ - R t * h₂ - h₃ - fraction P * e1
    constructor
    · rw [← e1]
      have hd : HasDerivAt (fun s => (Y s).1)
          (-p' t * (X t).1 + (1 - p t) * firstRate P (X t) (u t)) t :=
        (hpt.const_sub 1).mul h1
      convert hd using 1
      simp only [sub_eq_add_neg, neg_mul, add_comm]
    · rw [← e2]
      exact h2.add ((hpt.const_mul (fraction P)).mul h1)
  have hYi (proj : (ℝ × ℝ) → ℝ) (g : ℝ → ℝ)
      (hproj : ∀ t, 0 ≤ t → AbsolutelyContinuousOnInterval (fun t => proj (Y t)) 0 t)
      (hg : ∀ᵐ t, 0 < t → HasDerivAt (fun t => proj (Y t)) (R t * g (τ t)) t)
      (t : ℝ) (ht : 0 ≤ t) :
      proj (Y (τ.symm t)) = proj (Y (τ.symm 0)) + ∫ s in (0 : ℝ)..t, g s := by
    have hτ0' : τ.symm 0 = 0 := by
      apply τ.injective
      rw [τ.apply_symm_apply, hτ0]
    have ht' : 0 ≤ τ.symm t := hτ0' ▸ τ.symm.monotone ht
    rw [hτ0']
    have hi := integral_eq_of_ae_deriv ht' (hproj _ ht') hg
    rw [← reparam_integral hτ0 hτ ht', τ.apply_symm_apply] at hi
    exact hi
  refine ⟨(hYc.comp τ.symm.continuous).continuousOn, ?_, ?_⟩
  · apply hYi Prod.fst (fun t => firstRate P (Y (τ.symm t)) (v (τ.symm t))) haY₁
    filter_upwards [hdY] with t ht ht'
    simpa using (ht ht').1
  · apply hYi Prod.snd (fun t => secondRate P (Y (τ.symm t)) (v (τ.symm t))) haY₂
    filter_upwards [hdY] with t ht ht'
    simpa using (ht ht').2

/-- The fractional transformation adds a quadratic term to the perturbation derivative.
The same quadratic correction applies for either sign of the original perturbation. -/
private theorem hasDerivAt_fractional_perturbation {d J : ℝ → ℝ} {t L W j : ℝ}
    (hd : HasDerivAt d (L * d t + W) t) (hJ : HasDerivAt J j t)
    (hn : 1 + J t * d t ≠ 0) :
    HasDerivAt (fun s => d s / (1 + J s * d s))
      (L * (d t / (1 + J t * d t)) - (j + L * J t) * (d t / (1 + J t * d t)) ^ 2 +
        W / (1 + J t * d t) ^ 2) t := by
  have h : HasDerivAt (fun s => d s / (1 + J s * d s))
      (((L * d t + W) * (1 + J t * d t) - d t * (j * d t + J t * (L * d t + W))) /
        (1 + J t * d t) ^ 2) t :=
    hd.div ((hJ.mul hd).const_add 1) hn
  convert h using 1
  generalize he : 1 + J t * d t = N at hn ⊢
  field_simp [hn]
  linear_combination W * he

/-- **Singular arcs are not optimal** (Greene, Sanchez-Tapia and Sontag 2020, Theorem 16). Let
`α > 0`, and let `c / a ≤ V_c` and `c / b ≤ V_c` for the coefficients `a`, `b`, `c` of the line
of singular arcs (`lineA`, `lineB`, `lineC`). Let `u` with trajectory `x` be time-optimal from
`x₀` with failure time `T`, where `x₀ ∈ Ω_c` and `x₀₁ > 0`, and let `t₁` be such that
`x₁(t) + x₂(t) < V_c` for every `t ∈ [0, t₁)`. Then `u(t) ∈ {0, M}` for almost every
`t ∈ [0, t₁)`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.3, Eqs. (37)–(39), (49) and Theorem 14, and
Section 4.4, Theorem 16 and Eqs. (68)–(73). -/
public theorem bangBang_before_criticalLine (P : Params) (hα : 0 < P.α)
    (hA : lineC P / lineA P ≤ P.Vc) (hB : lineC P / lineB P ≤ P.Vc) {x₀ : ℝ × ℝ}
    {u : ℝ → ℝ} {x : ℝ → ℝ × ℝ} {T t₁ : ℝ} (hopt : IsTimeOptimal P x₀ u x T)
    (hx₀ : x₀ ∈ preFailureRegion P) (hx₀₁ : 0 < x₀.1)
    (hbefore : ∀ t ∈ Ico 0 t₁, tumourVolume (x t) < P.Vc) :
    ∀ᵐ t ∂(volume.restrict (Ico 0 t₁)), u t = 0 ∨ u t = P.M := by
  classical
  by_contra hbang
  have hu := hopt.admissible
  have hx := hopt.trajectory
  have hum : Measurable u := hu.measurable
  let m₀ (t : ℝ) := min (u t) (P.M - u t)
  have hm₀c : Measurable m₀ := by unfold m₀; fun_prop
  have hm₀ (t : ℝ) : m₀ t ∈ Icc 0 P.M :=
    ⟨le_min (hu.mem_Icc t).1 (sub_nonneg.mpr (hu.mem_Icc t).2),
      (min_le_left _ _).trans (hu.mem_Icc t).2⟩
  have hbad : ¬ ∀ᵐ t ∂(volume.restrict (Ioo 0 t₁)), m₀ t = 0 := by
    intro h
    apply hbang
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ico]
    filter_upwards [h] with t ht
    dsimp [m₀] at ht
    rcases min_cases (u t) (P.M - u t) with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (h.symm.trans ht)
    · exact Or.inr (by linarith)
  have htT : t₁ ≤ T := by
    by_contra! h
    let S := (T + t₁) / 2
    have hS_lt : S < t₁ := by dsimp [S]; linarith
    have hS : IsBelowCritical P x S :=
      fun t ht => (hbefore t ⟨ht.1, ht.2.trans_lt hS_lt⟩).le
    have := hopt.le u x S hu hx hopt.init hS
    dsimp [S] at this
    linarith
  -- Work on an initial compact interval strictly below the critical volume.
  obtain ⟨a₀, b₀, ha₀, hab₀, hb₀, _, hmass₀⟩ := exists_short_interval one_pos hbad
  have hb₀' : 0 < b₀ := ha₀.trans_lt hab₀
  have hmass : ¬ ∀ᵐ t ∂(volume.restrict (Ioo 0 b₀)), m₀ t = 0 := by
    intro h
    exact hmass₀ (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left ha₀) le_rfl) h)
  let X (t : ℝ) := x (max 0 t)
  have hX : Continuous X := hx.continuousOn.comp_continuous (by fun_prop) (fun _ => le_max_left _ _)
  have hXX : EqOn X x (Ici 0) := fun t ht => congrArg x (max_eq_right ht)
  let Z (t : ℝ) := X (min t b₀)
  have hZ : Continuous Z := by unfold Z; fun_prop
  let s := X '' Icc 0 b₀
  have hs : IsCompact s := isCompact_Icc.image hX
  have hne : s.Nonempty := (nonempty_Icc.mpr hb₀'.le).image X
  have hZmem (t : ℝ) : Z t ∈ s :=
    ⟨max 0 (min t b₀), ⟨le_max_left _ _, max_le hb₀'.le (min_le_right _ _)⟩,
      hXX (le_max_left _ _)⟩
  have hZX (t : ℝ) (ht : t ≤ b₀) : Z t = X t := by simp [Z, min_eq_left ht]
  have hstate (z : ℝ × ℝ) (hz : z ∈ s) :
      0 < z.1 ∧ 0 ≤ z.2 ∧ tumourVolume z < P.Vc := by
    obtain ⟨t, ht, rfl⟩ := hz
    rw [hXX ht.1]
    have h0₁ : 0 < (x 0).1 := hopt.init ▸ hx₀₁
    have h0₂ : 0 ≤ (x 0).2 := hopt.init ▸ hx₀.2.1
    exact ⟨hx.fst_pos hu h0₁ ht.1, hx.snd_nonneg hu h0₁.le h0₂ ht.1,
      hbefore t ⟨ht.1, ht.2.trans_lt hb₀⟩⟩
  let k := P.α + P.d
  have hk : 0 < k := by dsimp [k]; linarith [P.d_pos]
  have hq : fraction P ∈ Ioo 0 1 :=
    ⟨div_pos hα hk, (div_lt_iff₀ hk).2 (by linarith [P.d_pos])⟩
  have hstanding := (standing_assumption_iff hα).mp ⟨hA, hB⟩
  have hpr : 0 < P.pr := by
    have hc : 0 < (1 - P.Vc) / P.d := by
      exact div_pos (by linarith [P.Vc_lt, P.ε_nonneg]) P.d_pos
    have hb : 0 < P.α * (1 - P.pr) + P.d * P.pr :=
      add_pos_of_pos_of_nonneg (mul_pos hα (sub_pos.mpr P.pr_lt_one))
        (mul_nonneg P.d_pos.le P.pr_nonneg)
    linarith [hstanding.2, mul_pos hc hb, P.ε_nonneg]
  obtain ⟨e, j, K, he, heHalf, hj, hjHalf, hK, hKj, hbase, hbounds⟩ :=
    exists_clock_bounds hq hpr hs hne hstate
  have hKpos : 0 < K := by linarith
  have hℓ : 0 < j / (2 * K) := div_pos hj (by positivity)
  obtain ⟨a, b, ha, hab, hb, hlength, hlocal⟩ := exists_short_interval hℓ hmass
  let m := (Ioo a b).indicator m₀
  have hmc : Measurable m := hm₀c.indicator measurableSet_Ioo
  have hm0 (t : ℝ) (ht : t ∉ Ioo a b) : m t = 0 := indicator_of_notMem ht _
  have hm (t : ℝ) : m t ∈ Icc 0 P.M := by
    by_cases ht : t ∈ Ioo a b
    · simpa [m, ht] using hm₀ t
    · simpa [hm0 t ht] using P.M_pos.le
  have hmle (t : ℝ) : m t ≤ m₀ t := by
    by_cases ht : t ∈ Ioo a b
    · simp [m, ht]
    · rw [hm0 t ht]
      exact (hm₀ t).1
  have hmne : ¬ ∀ᵐ t ∂(volume.restrict (Ioc a b)), m t = 0 := by
    intro h
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo] at h
    apply hlocal
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h] with t ht ht'
    simpa [m, ht'] using ht ht'
  let L (t : ℝ) := -doseSlope P (Z t) (u t)
  have hLmeas : Measurable L := by
    unfold L doseSlope growth rateSlope invariantRate tumourVolume
    fun_prop
  have hL (t : ℝ) : |L t| ≤ K := by
    rw [show L t = -doseSlope P (Z t) (u t) from rfl, abs_neg]
    exact (hbounds _ (hZmem t) _ (hu.mem_Icc t) 0 (by simp [he.le])).2.2.2.1
  -- The quadratic correction points into the dose interval at each saturated dose.
  let j' (t : ℝ) := if u t ≤ P.M / 2 then -2 * K else 2 * K
  let J' := (Ioo a b).indicator j'
  have hJ'meas : Measurable J' := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    exact measurable_const.piecewise (measurableSet_le hu.measurable measurable_const)
      measurable_const
  have hJ'0 (t : ℝ) (ht : t ∉ Ioo a b) : J' t = 0 := indicator_of_notMem ht _
  have hJ' (t : ℝ) : |J' t| ≤ 2 * K := by
    by_cases ht : t ∈ Ioo a b
    · simp [J', ht, j']
      split_ifs <;> simp [abs_of_pos hKpos]
    · rw [hJ'0 t ht, abs_zero]
      positivity
  have iJ := bounded_intervalIntegrable hJ'meas hJ'
  let J (t : ℝ) := ∫ r in (0 : ℝ)..t, J' r
  have hJc : Continuous J := intervalIntegral.continuous_primitive iJ 0
  have hJ (t : ℝ) : |J t| ≤ j := by
    have hbnd := bounded_primitive_of_support ha hab.le hJ'0 hJ' iJ t
    have hlen := (lt_div_iff₀ (by positivity : 0 < 2 * K)).mp hlength
    exact hbnd.trans (by linarith only [hlen, mul_comm (2 * K) (b - a)])
  let c := min e (k * P.M / (128 * K)) / 2
  have hc : 0 < c := half_pos (lt_min he (div_pos (mul_pos hk P.M_pos) (by positivity)))
  have hce : 2 * c ≤ e := by dsimp [c]; linarith [min_le_left e (k * P.M / (128 * K))]
  have hcM : 2 * c ≤ k * P.M / (128 * K) := by
    dsimp [c]
    linarith [min_le_right e (k * P.M / (128 * K))]
  have hcHalf : c ≤ 1 / 2 := by linarith
  obtain ⟨δ, w, hδc, hwm, hδ, hδ0, ⟨t₀, ht₀, hδt₀⟩, hw, hδa, hδd⟩ :=
    exists_dose_perturbation ha hab hLmeas hL hmc hm hm0 hmne hc (by positivity : 0 < k / 128)
  let d (σ t : ℝ) := σ * δ t
  let denom (σ t : ℝ) := 1 + J t * d σ t
  let p (σ t : ℝ) := d σ t / denom σ t
  have hdabs (σ : ℝ) (hσ : |σ| = 1) (t : ℝ) : |d σ t| = δ t := by
    rw [show d σ t = σ * δ t from rfl, abs_mul, hσ, one_mul, abs_of_nonneg (hδ t).1]
  have hJd (σ : ℝ) (hσ : |σ| = 1) (t : ℝ) : |J t * d σ t| ≤ 1 / 2 := by
    rw [abs_mul, hdabs σ hσ t]
    calc
      _ ≤ j * c := mul_le_mul (hJ t) (hδ t).2 (hδ t).1 hj.le
      _ ≤ (1 / 2 : ℝ) * (1 / 2) := mul_le_mul hjHalf hcHalf hc.le (by norm_num)
      _ ≤ _ := by norm_num
  have hdenom (σ : ℝ) (hσ : |σ| = 1) (t : ℝ) : denom σ t ∈ Icc (1 / 2) (3 / 2) := by
    obtain ⟨hl, hr⟩ := abs_le.mp (hJd σ hσ t)
    dsimp [denom]
    exact ⟨by linarith, by linarith⟩
  have hdenom0 (σ : ℝ) (hσ : |σ| = 1) (t : ℝ) : 0 < denom σ t :=
    lt_of_lt_of_le (by norm_num) (hdenom σ hσ t).1
  have hpbound (σ : ℝ) (hσ : |σ| = 1) (t : ℝ) : |p σ t| ≤ 2 * c := by
    rw [show p σ t = d σ t / denom σ t from rfl, abs_div, hdabs σ hσ t,
      abs_of_pos (hdenom0 σ hσ t)]
    apply (div_le_iff₀ (hdenom0 σ hσ t)).2
    have := mul_le_mul_of_nonneg_left (hdenom σ hσ t).1 (by positivity : 0 ≤ 2 * c)
    linarith [(hδ t).2]
  have hp0 (σ t : ℝ) (ht : t ∉ Ioo a b) : p σ t = 0 := by
    simp [p, d, hδ0 t ht]
  let R (σ t : ℝ) := clockRate P (Z t) (p σ t)
  have hclock (σ : ℝ) (hσ : |σ| = 1) (t : ℝ) :=
    hbounds _ (hZmem t) _ (hu.mem_Icc t) _ ((hpbound σ hσ t).trans hce)
  have hRc (σ : ℝ) (hσ : |σ| = 1) : Continuous (R σ) := by
    have hpc : Continuous (p σ) := by
      unfold p
      exact (hδc.const_mul σ).div (by unfold denom d; fun_prop) (fun t => (hdenom0 σ hσ t).ne')
    unfold R clockRate
    apply Continuous.div (by unfold invariantRate tumourVolume; fun_prop) _
      (fun t => (hclock σ hσ t).1.ne')
    unfold invariantRate tumourVolume tilt
    fun_prop
  have hR0 (σ t : ℝ) (ht : t ∉ Ioo a b) : R σ t = 1 := by
    rw [show R σ t = clockRate P (Z t) (p σ t) from rfl, hp0 σ t ht]
    unfold clockRate
    have htilt : tilt (fraction P) 0 (Z t) = Z t := by simp [tilt]
    rw [htilt, div_self (hbase _ (hZmem t)).1.ne']
  -- The two signs give a strictly positive sum of the elapsed time gains.
  have hgains (t : ℝ) :
      2 ≤ R 1 t + R (-1) t ∧ (0 < δ t → 2 < R 1 t + R (-1) t) := by
    have hσpos : |(1 : ℝ)| = 1 := abs_one
    have hσneg : |(-1 : ℝ)| = 1 := by norm_num
    obtain ⟨hF, hJmax⟩ := hbase _ (hZmem t)
    have hJbound :=
      (mul_le_mul_of_nonneg_left (hJ t) (abs_nonneg (rateSlope P (Z t)))).trans_lt hJmax
    have hJδ : |J t * δ t| ≤ 1 / 2 := by simpa [d] using hJd 1 hσpos t
    have hG₁ := (hclock 1 hσpos t).1
    have hG₂ := (hclock (-1) hσneg t).1
    have hpos := symmetric_clock_gain (hδ t).1 hJδ hJbound hF
      (by simpa [p, denom, d] using hG₁)
      (by simpa [p, denom, d, sub_eq_add_neg] using hG₂)
    simpa [R, p, denom, d, sub_eq_add_neg] using hpos
  have hTpos : 0 < T := (hb₀'.trans hb₀).trans_le htT
  have hsum : 2 * T < (∫ s in (0 : ℝ)..T, R 1 s) + ∫ s in (0 : ℝ)..T, R (-1) s := by
    have hcont : Continuous (fun s => R 1 s + R (-1) s - 2) :=
      ((hRc 1 (by norm_num)).add (hRc (-1) (by norm_num))).sub continuous_const
    have hg := intervalIntegral.integral_pos hTpos hcont.continuousOn
      (fun s _ => sub_nonneg.mpr (hgains s).1)
      ⟨t₀, ⟨ha.trans ht₀.1.le, ht₀.2.le.trans (hb.le.trans (hb₀.le.trans htT))⟩,
        sub_pos.mpr ((hgains t₀).2 hδt₀)⟩
    have h₁ : IntervalIntegrable (R 1) volume 0 T := (hRc 1 (by norm_num)).intervalIntegrable 0 T
    have h₂ : IntervalIntegrable (R (-1)) volume 0 T :=
      (hRc (-1) (by norm_num)).intervalIntegrable 0 T
    have h₁₂ : IntervalIntegrable (fun s => R 1 s + R (-1) s) volume 0 T := h₁.add h₂
    have hconst : IntervalIntegrable (fun _ => (2 : ℝ)) volume 0 T := intervalIntegrable_const
    rw [intervalIntegral.integral_sub h₁₂ hconst, intervalIntegral.integral_add h₁ h₂,
      intervalIntegral.integral_const] at hg
    simp only [sub_zero, smul_eq_mul] at hg
    linarith
  obtain ⟨σ, hσ, hdelay⟩ : ∃ σ : ℝ, |σ| = 1 ∧ T < ∫ s in (0 : ℝ)..T, R σ s := by
    by_cases h : T < ∫ s in (0 : ℝ)..T, R 1 s
    · exact ⟨1, abs_one, h⟩
    · exact ⟨-1, by norm_num, by linarith [le_of_not_gt h]⟩
  let W (t : ℝ) := σ * w t / denom σ t ^ 2
  let p' (t : ℝ) := L t * p σ t - (J' t + L t * J t) * p σ t ^ 2 + W t
  have hdc : Continuous (denom σ) := by unfold denom d; fun_prop
  have hpc : Continuous (p σ) :=
    (hδc.const_mul σ).div hdc (fun t => (hdenom0 σ hσ t).ne')
  have hpac (t : ℝ) (ht : 0 ≤ t) : AbsolutelyContinuousOnInterval (p σ) 0 t := by
    have hdac := (hδa t ht).const_mul σ
    have hJac := (iJ 0 t).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hc : AbsolutelyContinuousOnInterval (fun _ => (1 : ℝ)) 0 t :=
      contDiffOn_const.absolutelyContinuousOnInterval
    have hd : AbsolutelyContinuousOnInterval (denom σ) 0 t := hc.fun_add (hJac.fun_mul hdac)
    exact hdac.fun_mul (ac_inv hd (hdenom σ hσ))
  have hpd : ∀ᵐ t, HasDerivAt (p σ) (p' t) t := by
    filter_upwards [hδd, ae_deriv_primitive iJ] with t hd hJd
    have hd' : HasDerivAt (d σ) (L t * d σ t + σ * w t) t := by
      convert hd.const_mul σ using 1
      dsimp [d]
      ring
    exact hasDerivAt_fractional_perturbation hd' hJd (hdenom0 σ hσ t).ne'
  have hW (t : ℝ) : |W t| ≤ k / 32 * m₀ t := by
    rw [show W t = σ * w t / denom σ t ^ 2 from rfl, abs_div, abs_mul, hσ, one_mul,
      abs_of_nonneg (sq_nonneg (denom σ t))]
    apply (div_le_iff₀ (sq_pos_of_pos (hdenom0 σ hσ t))).2
    have hden : 1 / 4 ≤ denom σ t ^ 2 := by
      nlinarith [(hdenom σ hσ t).1, sq_nonneg (denom σ t - 1 / 2)]
    calc
      _ ≤ k / 128 * m t := hw t
      _ ≤ k / 128 * m₀ t := mul_le_mul_of_nonneg_left (hmle t) (by positivity)
      _ = (k / 32 * m₀ t) * (1 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by have := (hm₀ t).1; positivity)
  let v (t : ℝ) := u t +
    (p' t + doseSlope P (Z t) (u t) * p σ t + doseRemainder P (Z t) (u t) (p σ t) * p σ t ^ 2) /
      (k * R σ t * (1 - p σ t))
  have hvm : Measurable v := by
    unfold v p' W doseRemainder doseSlope growth rateSlope rateCurvature invariantRate
      tumourVolume tilt
    have hRm := (hRc σ hσ).measurable
    fun_prop
  have hW0 (t : ℝ) (ht : t ∉ Ioo a b) : W t = 0 := by
    have hz := hw t
    rw [hm0 t ht, mul_zero, abs_nonpos_iff] at hz
    simp [W, hz]
  have hv0 (t : ℝ) (ht : t ∉ Ioo a b) : v t = u t := by
    simp [v, p', hp0 σ t ht, hW0 t ht]
  have hv : IsAdmissible P v := ⟨hvm, fun t => by
    by_cases ht : t ∈ Ioo a b
    · have hLJ := (mul_le_mul (hL t) (hJ t) (abs_nonneg (J t)) hKpos.le).trans hKj
      rw [← abs_mul] at hLJ
      have h := corrected_dose_mem hk P.M_pos hK (hu.mem_Icc t)
        ((hpbound σ hσ t).trans (hce.trans heHalf)) ((hpbound σ hσ t).trans hcM)
        (hclock σ hσ t).2.1 (hclock σ hσ t).2.2.2.2 hLJ (hW t)
      convert h using 2
      dsimp [v, p', J', j', L] at *
      rw [indicator_of_mem ht]
      ring
    · rw [hv0 t ht]
      exact hu.mem_Icc t⟩
  obtain ⟨τ, hτ, hτd⟩ := exists_time_change (hRc σ hσ) (fun t => (hclock σ hσ t).2.1)
  have hτ0 : τ 0 = 0 := by rw [hτ]; simp
  have hτ0' : τ.symm 0 = 0 := by
    apply τ.injective
    rw [τ.apply_symm_apply, hτ0]
  have hτT : T < τ T := by rw [hτ]; exact hdelay
  -- Express the perturbed state and dose in their physical time.
  let y (t : ℝ) := tilt (fraction P) (p σ (τ.symm t)) (X (τ.symm t))
  have hy : IsTrajectory P (v ∘ τ.symm) y := by
    apply tilt_trajectory hu hx hX hXX hpc hpac hpd _ _ hτ0 hτd
    · intro t _
      by_cases ht : t ∈ Ioo a b
      · have hz := hZX t (ht.2.trans hb).le
        rw [← hz]
        exact div_mul_cancel₀ _ (hclock σ hσ t).1.ne'
      · rw [hR0 σ t ht, hp0 σ t ht, one_mul]
        simp [tilt]
    · intro t _
      by_cases ht : t ∈ Ioo a b
      · have hz := hZX t (ht.2.trans hb).le
        rw [← hz, ← dose_offset P (Z t) (u t) (p σ t)
          (hbase _ (hZmem t)).1.ne' (hclock σ hσ t).1.ne']
        have hD : 0 < k * R σ t * (1 - p σ t) :=
          mul_pos (mul_pos hk (lt_of_lt_of_le (by norm_num) (hclock σ hσ t).2.1))
            (by linarith [(abs_le.mp (hpbound σ hσ t)).2, hce, heHalf])
        change _ * (u t + _ / _ - u t) = _
        rw [add_sub_cancel_left, mul_div_cancel₀ _ hD.ne']
        ring
      · simp [hv0 t ht, hR0 σ t ht, hp0 σ t ht, p', hW0 t ht, tilt]
  have hyv : IsBelowCritical P y (τ T) := by
    intro t ht
    have htime : τ.symm t ∈ Icc 0 T :=
      ⟨hτ0' ▸ τ.symm.monotone ht.1, by simpa using τ.symm.monotone ht.2⟩
    by_cases hi : τ.symm t ∈ Ioo a b
    · have hz := hZX (τ.symm t) (hi.2.trans hb).le
      simpa only [y, hz] using (hclock σ hσ (τ.symm t)).2.2.1
    · simpa [y, hp0 σ _ hi, tilt, hXX htime.1] using hopt.belowCritical (τ.symm t) htime
  have hy0 : y 0 = x₀ := by
    change tilt (fraction P) (p σ (τ.symm 0)) (X (τ.symm 0)) = x₀
    rw [hτ0', hp0 σ 0 (fun h => (not_lt_of_ge ha) h.1), hXX le_rfl]
    simpa [tilt] using hopt.init
  have hvc : IsAdmissible P (v ∘ τ.symm) :=
    ⟨hv.measurable.comp τ.symm.continuous.measurable, fun t => hv.mem_Icc (τ.symm t)⟩
  exact (not_lt_of_ge (hopt.le _ _ _ hvc hy hy0 hyv)) hτT

end WantedExt.Biology.CancerGenomics.InducedResistanceDosingWanted
