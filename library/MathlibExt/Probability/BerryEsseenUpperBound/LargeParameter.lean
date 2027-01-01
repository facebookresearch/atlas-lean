/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenUpperBound.Envelope
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The integral bound for large parameters

The envelope of the smoothing error has the integral bound `HasIntegralBound m l` for all real
numbers `m ≥ 128` and `0 < l ≤ 1` (`hasIntegralBound_of_le`).
-/

@[expose] public section

open MeasureTheory Real Set

namespace MathlibExt.Probability.BerryEsseenUpperBound

/-! ### Bounds for the ingredients of the envelope -/

/-- The function `exp (-x ^ 2 / 2)` is nonincreasing on `[0, ∞)`. -/
private lemma normalCharFun_le_of_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    normalCharFun y ≤ normalCharFun x := by
  unfold normalCharFun
  rw [Real.exp_le_exp]
  nlinarith

/-- For `0 ≤ t ≤ 1`, the kernel weight at `t` is at most `1`. -/
private lemma kernelWeight_le_one {t : ℝ} (ht : 0 ≤ t) (hl : t ≤ 1) : kernelWeight t ≤ 1 := by
  have h0 : 0 ≤ 1 - t := by linarith
  have h : 2 / (1 + t) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hp : 0 ≤ cotangentBound t := by unfold cotangentBound; positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  rcases le_total t (1 / 2) with h1 | h1
  · have hi : cotangentBound t ≤ 7 / 6 * t := by
      rw [cotangentBound, div_le_iff₀ pi_pos]; nlinarith [pi_gt_three]
    nlinarith [pow_le_pow_left₀ hp hi 2]
  · have hi : cotangentBound t ≤ t := by
      rw [cotangentBound, div_le_iff₀ pi_pos]
      nlinarith [pi_gt_three]
    nlinarith

/-- For `0 ≤ s ≤ t ≤ 1`, the shape function of the modulus bound is at least `(1 - t) ^ 2` at `s`.
-/
private lemma one_sub_sq_le_modulusShape {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (1 - t) ^ 2 ≤ modulusShape s := by
  have h₀ : 0 ≤ 1 - s := by linarith
  apply le_trans (b := (1 - s) ^ 2)
  · nlinarith
  unfold modulusShape
  split_ifs with h
  · nlinarith
  · exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)

/-- For `0 ≤ s ≤ t ≤ 1` and `0 ≤ y`, the decay rate at `y` and `modulusShape s` is at least
`(1 - t) ^ 2`. -/
private lemma one_sub_sq_le_decayRate {s t y : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hy : 0 ≤ y) : (1 - t) ^ 2 ≤ decayRate y (modulusShape s) := by
  have h := one_sub_sq_le_modulusShape hs hst ht
  have ha : 0 ≤ modulusShape s := (sq_nonneg _).trans h
  let z := min (y * modulusShape s) 1
  have hz : 0 ≤ z := le_min (by positivity) zero_le_one
  have hl : z ≤ 1 := min_le_right _ _
  have hp : 1 ≤ negLogRatio z := by
    have he : 1 ≤ 2 / (2 - z) := (one_le_div (by linarith)).mpr (by linarith)
    unfold negLogRatio; dsimp only
    exact one_le_mul_of_one_le_of_one_le he (by linarith [sq_nonneg (z / (2 - z)),
      (show 0 ≤ (z / (2 - z)) ^ 4 by positivity)])
  exact le_min (by nlinarith) (h.trans (le_mul_of_one_le_right ha hp))

/-- For `0 < t ≤ 1 / 32`, `π` times the kernel weight at `1 - t` is at most `1.09`. -/
private lemma pi_mul_kernelWeight_one_sub_le {t : ℝ} (ht : 0 < t) (hl : t ≤ 1 / 32) :
    π * kernelWeight (1 - t) ≤ 109 / 100 := by
  have hp := pi_pos
  have h0 : 0 ≤ 1 - t := by linarith
  have hb : π * cotangentBound (1 - t) ≤ 16 / 15 := by
    rw [cotangentBound, sub_sub_cancel, mul_div_cancel₀ _ pi_ne_zero]
    have hd : 2 / (1 + (1 - t)) ≤ 64 / 63 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 + (1 - t))]; linarith
    have h2 : 0 ≤ 2 / (1 + (1 - t)) + 3 / 2 * t := by positivity
    exact le_trans (mul_le_of_le_one_left h2 (by linarith : 1 - t ≤ 1)) (by linarith)
  have hi : 0 ≤ π * cotangentBound (1 - t) := by
    unfold cotangentBound; rw [sub_sub_cancel]; positivity
  have hw : (π * kernelWeight (1 - t)) ^ 2 ≤ (109 / 100 : ℝ) ^ 2 := by
    rw [mul_pow, kernelWeight, Real.sq_sqrt (by positivity), sub_sub_cancel, mul_add,
      ← mul_pow π (cotangentBound (1 - t))]
    have h1 := mul_le_mul (show π ^ 2 ≤ 10 by nlinarith [pi_lt_d2])
      (pow_le_pow_left₀ ht.le hl 2) (sq_nonneg t) (by norm_num)
    linarith [pow_le_pow_left₀ hi hb 2]
  nlinarith

/-! ### A majorant of the envelope -/

/-- The number `exp (-(T * t) ^ 2 / 2) + (U * t) ^ 2 / 5 * exp (-(U * t) ^ 2 / 2)` with
`U = 0.96 * T`. -/
private noncomputable def nearMajorant (T t : ℝ) : ℝ :=
  normalCharFun (T * t) + 1 / 5 * ((96 / 100 * T) * t) ^ 2 * normalCharFun ((96 / 100 * T) * t)

/-- The number `2 * (1 - t) * exp (-(T * (1 - t) / 2) ^ 2 / 2)`. -/
private noncomputable def backMajorant (T t : ℝ) : ℝ :=
  2 * (1 - t) * normalCharFun (T / 2 * (1 - t))

/-- The number `2048 * t * exp (-(T * t / 2) ^ 2 / 2)`. -/
private noncomputable def farMajorant (T t : ℝ) : ℝ := 2048 * t * normalCharFun (T / 2 * t)

/-- The sum of `nearMajorant T t`, `backMajorant T t` and, for `1 / 32 < t` only, `farMajorant T t`.
-/
private noncomputable def largeMajorant (T t : ℝ) : ℝ :=
  nearMajorant T t + backMajorant T t + (Ioi (1 / 32)).indicator (farMajorant T) t

/-- For `128 ≤ m`, `0 < l ≤ 1` and `0 < t ≤ 1 / 32`, the envelope is at most
`nearMajorant (π * m) t`. -/
private lemma envelope_le_nearMajorant {m l t : ℝ} (hm : 128 ≤ m) (hl : 0 < l) (hl' : l ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 1 / 32) : envelope m l t ≤ nearMajorant (π * m) t := by
  have hp := pi_pos
  have h1 : t ≤ 1 := by linarith
  have hw : 0 ≤ kernelWeight (1 - t) := sqrt_nonneg _
  have hs : 0 ≤ (1 + l) * t / 2 := by positivity
  have hst : (1 + l) * t / 2 ≤ t := by nlinarith
  let R := decayRate ((l * (π * t)) ^ 2) (modulusShape ((1 + l) * t / 2))
  have hr : (31 / 32 : ℝ) ^ 2 ≤ R := by
    apply le_trans _ (one_sub_sq_le_decayRate hs hst h1 (sq_nonneg _)); nlinarith
  have hr' : (96 / 100 * m) ^ 2 ≤ (m ^ 2 - l ^ 2) * R := by
    have h : (m ^ 2 - 1) * (31 / 32) ^ 2 ≤ (m ^ 2 - l ^ 2) * R :=
      mul_le_mul (by nlinarith) hr (by norm_num) (by nlinarith)
    nlinarith
  have hg : exp (-(m ^ 2 - l ^ 2) * (π * t) ^ 2 * R / 2) ≤
      normalCharFun (96 / 100 * (π * m) * t) := by
    rw [normalCharFun, exp_le_exp]; linarith [mul_le_mul_of_nonneg_right hr' (sq_nonneg (π * t))]
  have hsq : √(1 + (3 * l ^ 2 * (π * t) / 4) ^ 2) ≤ 101 / 100 := by
    have hh : 3 * l ^ 2 * (π * t) / 4 ≤ 3 * 1 * (4 * (1 / 32)) / 4 := by
      have hh : l ^ 2 ≤ 1 := by nlinarith
      gcongr; exact pi_le_four
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [pow_le_pow_left₀ (by positivity) hh 2]⟩
  have hc : (1 - t) * kernelWeight (1 - t) * m ^ 2 * π ^ 3 * t ^ 2 / 6 *
      √(1 + (3 * l ^ 2 * (π * t) / 4) ^ 2) ≤ 1 / 5 * (96 / 100 * (π * m) * t) ^ 2 := by
    have ha := mul_le_mul (pi_mul_kernelWeight_one_sub_le ht ht') hsq (sqrt_nonneg _) (by norm_num)
    have hh := mul_le_of_le_one_left (mul_nonneg (mul_nonneg hp.le hw)
      (sqrt_nonneg (1 + (3 * l ^ 2 * (π * t) / 4) ^ 2))) (show 1 - t ≤ 1 by linarith)
    linarith [mul_le_mul_of_nonneg_right (hh.trans ha) (sq_nonneg (π * m * t)),
      sq_nonneg (π * m * t)]
  unfold envelope nearMajorant
  dsimp only
  apply (min_le_right _ _).trans
  rw [add_comm (normalCharFun _), show m * (π * t) = π * m * t by ring]
  exact add_le_add (mul_le_mul hc hg (exp_pos _).le (by positivity))
    (mul_le_of_le_one_left (exp_pos _).le (kernelWeight_le_one ht.le h1))

/-- For `128 ≤ m`, `0 < l ≤ 1` and `1 / 32 < t < 1`, the envelope is at most
`backMajorant (π * m) t + farMajorant (π * m) t`. -/
private lemma envelope_le_backMajorant_add_farMajorant {m l t : ℝ} (hm : 128 ≤ m) (hl : 0 < l)
    (hl' : l ≤ 1) (ht : 1 / 32 < t) (ht' : t < 1) :
    envelope m l t ≤ backMajorant (π * m) t + farMajorant (π * m) t := by
  have hs : 0 < t := by linarith
  have hp := pi_pos
  have hw := kernelWeight_le_one (t := 1 - t) (by linarith) (by linarith)
  have hv : 0 ≤ kernelWeight (1 - t) := sqrt_nonneg _
  have ht0 : 0 < 1 - t := by linarith
  have hm0 : 0 < m := by linarith
  let T := π * m
  have hT : 0 < T := by unfold T; positivity
  have hh : 1 / t ≤ 1024 * t := by rw [div_le_iff₀ hs]; nlinarith
  have hw' : (1 - t) / t * kernelWeight (1 - t) ≤ (1 - t) / t :=
    mul_le_of_le_one_right (by positivity) hw
  have hg' : normalCharFun (m * (π * t)) / (π * t) ≤ 1024 * t * normalCharFun (T / 2 * t) := by
    rw [div_eq_inv_mul]
    have hi : (π * t)⁻¹ ≤ 1024 * t := by
      rw [← one_div]
      exact le_trans (div_le_div_of_nonneg_left zero_le_one hs (by nlinarith [pi_gt_three])) hh
    exact mul_le_mul hi (normalCharFun_le_of_le (by positivity)
      (by unfold T; nlinarith [mul_pos (mul_pos hp hm0) hs])) (exp_pos _).le (by positivity)
  let R := decayRate ((l * (π * t)) ^ 2) (modulusShape ((1 + l) * t / 2))
  have hr : (1 - t) ^ 2 ≤ R :=
    one_sub_sq_le_decayRate (by positivity) (by nlinarith) ht'.le (sq_nonneg _)
  have hf : exp (-(m * (π * t)) ^ 2 * R / 2) ≤ normalCharFun (T * t * (1 - t)) := by
    rw [normalCharFun, exp_le_exp, show m * (π * t) = T * t by unfold T; ring]
    linarith [mul_le_mul_of_nonneg_left hr (sq_nonneg (T * t))]
  unfold envelope
  dsimp only
  apply (min_le_left _ _).trans
  change _ ≤ backMajorant T t + farMajorant T t
  unfold backMajorant farMajorant
  rcases le_total t (1 / 2) with h | h
  · have h1 : (1 - t) / t * kernelWeight (1 - t) ≤ 1024 * t :=
      hw'.trans ((div_le_div_of_nonneg_right (by linarith : 1 - t ≤ 1) hs.le).trans hh)
    have h2 := hf.trans (normalCharFun_le_of_le (show 0 ≤ T / 2 * t by positivity)
      (by linarith [mul_nonneg (mul_nonneg hT.le hs.le) (sub_nonneg.mpr h)]))
    have h3 := mul_le_mul h1 h2 (exp_pos _).le (by positivity)
    have h4 : 0 ≤ 2 * (1 - t) * normalCharFun (T / 2 * (1 - t)) := by
      unfold normalCharFun; positivity
    unfold R at h3
    linarith only [h3, h4, hg']
  · have h1 : (1 - t) / t * kernelWeight (1 - t) ≤ 2 * (1 - t) := by
      apply hw'.trans; rw [div_le_iff₀ hs]; nlinarith
    have h2 := hf.trans (normalCharFun_le_of_le (show 0 ≤ T / 2 * (1 - t) by positivity)
      (by linarith [mul_nonneg (mul_nonneg hT.le ht0.le) (sub_nonneg.mpr h)]))
    have h3 := mul_le_mul h1 h2 (exp_pos _).le (by positivity)
    exact add_le_add h3 (hg'.trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le))

/-- For `128 ≤ m`, `0 < l ≤ 1` and `0 < t < 1`, the envelope is at most `largeMajorant (π * m) t`.
-/
private lemma envelope_le_largeMajorant {m l t : ℝ} (hm : 128 ≤ m) (hl : 0 < l) (hl' : l ≤ 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : envelope m l t ≤ largeMajorant (π * m) t := by
  obtain ⟨hs, ht'⟩ := ht
  have h1 : 0 < 1 - t := by linarith
  unfold largeMajorant
  rcases le_total t (1 / 32) with h | h
  · rw [indicator_of_notMem (show t ∉ Ioi (1 / 32) from not_lt.mpr h), add_zero]
    exact (envelope_le_nearMajorant hm hl hl' hs h).trans (le_add_of_nonneg_right
      (by unfold backMajorant normalCharFun; positivity))
  rcases h.eq_or_lt with h | h
  · rw [indicator_of_notMem (show t ∉ Ioi (1 / 32) from not_lt.mpr h.ge), add_zero]
    exact (envelope_le_nearMajorant hm hl hl' hs h.ge).trans (le_add_of_nonneg_right
      (by unfold backMajorant normalCharFun; positivity))
  · rw [indicator_of_mem (show t ∈ Ioi (1 / 32) from h), add_assoc]
    exact (envelope_le_backMajorant_add_farMajorant hm hl hl' h ht').trans
      (le_add_of_nonneg_left (by unfold nearMajorant normalCharFun; positivity))

/-! ### The integral of the majorant -/

/-- For `0 < T`, the integral of `exp (-(T * t) ^ 2 / 2)` over `0 < t < 1` is at most
`0.41 * π / T`. -/
private lemma setIntegral_normalCharFun_mul_le {T : ℝ} (hT : 0 < T) :
    (∫ t in Ioo (0 : ℝ) 1, normalCharFun (T * t)) ≤ (41 / 100) * π / T := by
  have he : (fun t => normalCharFun (T * t)) = fun t => exp (-(T ^ 2 / 2) * t ^ 2) := by
    ext t
    rw [normalCharFun]
    congr 1
    ring
  refine (setIntegral_mono_set (integrable_normalCharFun_mul hT).integrableOn
    (ae_of_all _ fun t => (exp_pos _).le)
    (show Ioo (0 : ℝ) 1 ⊆ Ioi 0 from Ioo_subset_Ioi_self).eventuallySubset).trans ?_
  rw [he, integral_gaussian_Ioi, div_le_iff₀ two_pos]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  field_simp
  nlinarith [pi_gt_three]

/-- The function `exp (-(T * u) ^ 2 / 2)` of `u` has the derivative
`-T ^ 2 * t * exp (-(T * t) ^ 2 / 2)` at `t`. -/
private lemma hasDerivAt_normalCharFun_mul (T t : ℝ) : HasDerivAt (fun u => normalCharFun (T * u))
    (-(T ^ 2) * t * normalCharFun (T * t)) t := by
  unfold normalCharFun
  exact (((((hasDerivAt_id' t).const_mul T).pow 2).neg.div_const 2).exp).congr_deriv
    (by simp only [Pi.neg_apply, Pi.pow_apply]; ring)

/-- For `0 < T`, the integral of `(T * t) ^ 2 * exp (-(T * t) ^ 2 / 2)` over `0 < t < 1` is at most
`0.41 * π / T`. -/
private lemma setIntegral_sq_mul_normalCharFun_mul_le {T : ℝ} (hT : 0 < T) :
    (∫ t in Ioo (0 : ℝ) 1, (T * t) ^ 2 * normalCharFun (T * t)) ≤ (41 / 100) * π / T := by
  have hd (t : ℝ) : HasDerivAt (fun t => t * normalCharFun (T * t))
      (normalCharFun (T * t) - (T * t) ^ 2 * normalCharFun (T * t)) t :=
    ((hasDerivAt_id' t).mul (hasDerivAt_normalCharFun_mul T t)).congr_deriv (by ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => hd t) (Continuous.intervalIntegrable (by unfold normalCharFun; fun_prop) _ _)
  have h1 : IntegrableOn (fun t => (T * t) ^ 2 * normalCharFun (T * t)) (Ioo 0 1) :=
    (Continuous.integrableOn_Icc (by unfold normalCharFun; fun_prop)).mono_set Ioo_subset_Icc_self
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_sub (integrable_normalCharFun_mul hT).integrableOn h1, mul_one, one_mul,
    zero_mul] at h
  linarith [(setIntegral_normalCharFun_mul_le hT), show 0 < normalCharFun T from exp_pos _]

/-- For `0 < T`, the integral of `nearMajorant T` over `(0, 1)` is at most `π / (2 * T)`. -/
private lemma setIntegral_nearMajorant_le {T : ℝ} (hT : 0 < T) :
    (∫ t in Ioo (0 : ℝ) 1, nearMajorant T t) ≤ 1 / 2 * π / T := by
  let U : ℝ := 96 / 100 * T
  have hU : 0 < U := by unfold U; positivity
  have hi : IntegrableOn (fun t => 1 / 5 * (U * t) ^ 2 * normalCharFun (U * t)) (Ioo 0 1) :=
    (Continuous.integrableOn_Icc (by unfold normalCharFun; fun_prop)).mono_set Ioo_subset_Icc_self
  unfold nearMajorant
  rw [integral_add (integrable_normalCharFun_mul hT).integrableOn hi]
  simp only [mul_assoc (1 / 5 : ℝ), integral_const_mul]
  apply le_trans (add_le_add (setIntegral_normalCharFun_mul_le hT) (mul_le_mul_of_nonneg_left
    (setIntegral_sq_mul_normalCharFun_mul_le hU) (show (0 : ℝ) ≤ 1 / 5 by norm_num)))
  unfold U
  field_simp
  norm_num

/-- For `0 < T`, the integral of `backMajorant T` over `(0, 1)` is at most `8 / T ^ 2`. -/
private lemma setIntegral_backMajorant_le {T : ℝ} (hT : 0 < T) :
    (∫ t in Ioo (0 : ℝ) 1, backMajorant T t) ≤ 8 / T ^ 2 := by
  let F (t : ℝ) := 8 / T ^ 2 * normalCharFun (T / 2 * (1 - t))
  have hd (t : ℝ) : HasDerivAt F (backMajorant T t) t := by
    have h := (hasDerivAt_normalCharFun_mul (T / 2) (1 - t)).comp t ((hasDerivAt_id' t).const_sub 1)
    exact (h.const_mul (8 / T ^ 2)).congr_deriv (by unfold backMajorant; field_simp; ring)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by unfold backMajorant normalCharFun; fun_prop) _ _)]
  have he : F 1 = 8 / T ^ 2 := by simp [F, normalCharFun]
  rw [he]
  exact sub_le_self _ (by unfold F normalCharFun; positivity)

/-- For `384 ≤ T`, the integral of `farMajorant T` over `(1 / 32, 1)` is at most `1 / T ^ 2`. -/
private lemma setIntegral_farMajorant_le {T : ℝ} (hT : 384 ≤ T) :
    (∫ t in Ioo (0 : ℝ) 1, (Ioi (1 / 32)).indicator (farMajorant T) t) ≤ 1 / T ^ 2 := by
  have hT' : 0 < T := by linarith
  let F (t : ℝ) := -(8192 / T ^ 2) * normalCharFun (T / 2 * t)
  have hd (t : ℝ) : HasDerivAt F (farMajorant T t) t :=
    ((hasDerivAt_normalCharFun_mul (T / 2) t).const_mul (-(8192 / T ^ 2))).congr_deriv
      (by unfold farMajorant; field_simp; ring)
  have he : Ioo (0 : ℝ) 1 ∩ Ioi (1 / 32) = Ioo (1 / 32) 1 := by
    rw [Ioo_inter_Ioi, max_eq_right (by norm_num)]
  rw [setIntegral_indicator measurableSet_Ioi, he, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) / 32 ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by unfold farMajorant normalCharFun; fun_prop) _ _)]
  have hg : normalCharFun (T / 2 * (1 / 32)) ≤ 1 / 8192 := by
    apply (normalCharFun_le_of_le (by norm_num : (0 : ℝ) ≤ 6) (by linarith)).trans
    rw [normalCharFun, neg_div, Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    calc (8192 : ℝ) = 2 ^ 13 := by norm_num
      _ ≤ (exp 1) ^ 13 := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
      _ ≤ exp (6 ^ 2 / 2) := by rw [← Real.exp_nat_mul, exp_le_exp]; norm_num
  have hn : F 1 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (exp_pos _).le
  apply le_trans (sub_le_sub hn (le_refl (F (1 / 32))))
  rw [zero_sub]
  unfold F
  field_simp
  rw [show T / (2 * 32) = T / 2 * (1 / 32) by ring]
  linarith

/-- **Integral bound for large parameters.** For all real numbers $m \ge 128$ and $0 < l \le 1$, the
envelope has the integral bound at $m$ and $l$. -/
theorem hasIntegralBound_of_le {m l : ℝ} (hm : 128 ≤ m) (hl : 0 < l) (hl' : l ≤ 1) :
    HasIntegralBound m l := by
  let T := π * m
  have hT : 384 ≤ T := by unfold T; nlinarith [pi_gt_three]
  have hp : 0 < T := by linarith
  have hm' : 0 < m := by linarith
  have hn : IntegrableOn (nearMajorant T) (Ioo 0 1) := (Continuous.integrableOn_Icc
    (by unfold nearMajorant normalCharFun; fun_prop)).mono_set Ioo_subset_Icc_self
  have hb : IntegrableOn (backMajorant T) (Ioo 0 1) := (Continuous.integrableOn_Icc
    (by unfold backMajorant normalCharFun; fun_prop)).mono_set Ioo_subset_Icc_self
  have hf : IntegrableOn (farMajorant T) (Ioo 0 1) := (Continuous.integrableOn_Icc
    (by unfold farMajorant normalCharFun; fun_prop)).mono_set Ioo_subset_Icc_self
  have hf' := hf.indicator (measurableSet_Ioi (a := (1 : ℝ) / 32))
  have hn' : IntegrableOn (fun t => nearMajorant T t + backMajorant T t) (Ioo 0 1) := hn.add hb
  refine ⟨largeMajorant T, hn'.add hf',
    fun t ht => envelope_le_largeMajorant hm hl hl' ht, ?_⟩
  unfold largeMajorant
  rw [integral_add hn' hf', integral_add hn hb]
  have hg : normalCharFun T ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hl : normalCharFun T / (π * T ^ 2) ≤ 1 / T ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pi_gt_three]
  apply le_trans (add_le_add (add_le_add (add_le_add (setIntegral_nearMajorant_le hp)
    (setIntegral_backMajorant_le hp)) (setIntegral_farMajorant_le hT)) hl)
  unfold T
  field_simp
  nlinarith [mul_le_mul (by nlinarith [pi_gt_three] : 9 ≤ π ^ 2) hm (by norm_num) (sq_nonneg _)]

end MathlibExt.Probability.BerryEsseenUpperBound
