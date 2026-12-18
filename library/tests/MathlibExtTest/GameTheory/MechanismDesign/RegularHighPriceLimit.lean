/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RegularHighPriceLimit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Tests for the high-price limit of a regular law

Clients, each through the public theorem:
* the shifted equal-revenue law of `1 - q`, with tail `1/(p + 1)` at `p > 0`: raw value `0` at
  `q = 0`, right limit `1`, high-price limit `1`;
* the heavy-tailed law of the curve `1 + 2q` (infinite mean): high-price limit `1`;
* the point mass at `1`: right limit and high-price limit `0`;
* the point mass at `-1` is refused: it has mass below `0`, and its unrestricted quantile is
  `-1`, so its raw curve is negative.

The affine-curve computations are adapted from the test of `JQAux.Lemma12Law`.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExtTest.GameTheory.MechanismDesign.RegularHighPriceLimit

section Affine

variable {b m : ℝ}

private lemma affine_concave : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => b + m * q) :=
  ⟨convex_Icc 0 1, fun x _ y _ s t _ _ hst => le_of_eq (by
    simp only [smul_eq_mul]
    have : t = 1 - s := by linarith
    subst this; ring)⟩

private lemma affine_cont : ContinuousOn (fun q : ℝ => b + m * q) (Icc 0 1) :=
  (continuous_const.add (continuous_const.mul continuous_id)).continuousOn

private lemma sellQuantile_affine (hb : 0 ≤ b) (v : ℝ) :
    sellQuantile (fun q => b + m * q) v = if v ≤ b + m then 1 else b / (v - m) := by
  split_ifs with hv
  · have hs : sellSet (fun q => b + m * q) v = Icc 0 1 := by
      ext q
      simp only [sellSet, mem_ofPred_eq, mem_Icc]
      constructor
      · exact fun h => h.1
      · intro hq
        refine ⟨hq, ?_⟩
        nlinarith [hq.1, hq.2]
    rw [sellQuantile, hs, csSup_Icc zero_le_one]
  · push Not at hv
    have hvm : 0 < v - m := by linarith
    have hs : sellSet (fun q => b + m * q) v = Icc 0 (b / (v - m)) := by
      ext q
      simp only [sellSet, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨⟨hq0, _⟩, h⟩
        exact ⟨hq0, by rw [le_div_iff₀ hvm]; linarith⟩
      · rintro ⟨hq0, h⟩
        have hb1 : b / (v - m) ≤ 1 := by rw [div_le_one hvm]; linarith
        have hq1 : q ≤ 1 := h.trans hb1
        rw [le_div_iff₀ hvm] at h
        exact ⟨⟨hq0, hq1⟩, by linarith⟩
    rw [sellQuantile, hs, csSup_Icc (div_nonneg hb hvm.le)]

private lemma acceptProb_affine (hb : 0 ≤ b) (v : ℝ) :
    acceptProb (valueLaw fun q => b + m * q) v = if v ≤ b + m then 1 else b / (v - m) := by
  rw [acceptProb, valueLaw_real_Ici affine_concave affine_cont (by simpa using hb),
    sellQuantile_affine hb]

private lemma real_Iio_affine (hb : 0 ≤ b) (v : ℝ) :
    (valueLaw fun q => b + m * q).real (Iio v) = 1 - if v ≤ b + m then 1 else b / (v - m) := by
  rw [valueLaw_real_Iio affine_concave affine_cont (by simpa using hb), sellQuantile_affine hb]

private lemma support_affine (hb : 0 ≤ b) (hbm : 0 ≤ b + m) :
    (valueLaw fun q => b + m * q) (Iio 0) = 0 := by
  have h := real_Iio_affine (m := m) hb 0
  simp only [hbm, ↓reduceIte, sub_self] at h
  rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at h

private lemma quantilePrice_affine (hb : 0 ≤ b) {q : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) 1) : quantilePrice (valueLaw fun q => b + m * q) q = m + b / q := by
  have hq0 := hq.1
  have hbq : b ≤ b / q := by rw [le_div_iff₀ hq0]; nlinarith [hq.2]
  have hs : {v | q ≤ acceptProb (valueLaw fun q => b + m * q) v} = Iic (m + b / q) := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic, acceptProb_affine hb]
    split_ifs with hv
    · simp only [hq.2, true_iff]; linarith
    · push Not at hv
      have hvm : 0 < v - m := by linarith
      rw [le_div_iff₀ hvm]
      constructor
      · intro h
        rw [le_div_iff₀ hq0] at hbq
        have : v - m ≤ b / q := by rw [le_div_iff₀ hq0]; linarith
        linarith
      · intro h
        have : v - m ≤ b / q := by linarith
        rw [le_div_iff₀ hq0] at this
        linarith
  rw [quantilePrice, hs, csSup_Iic]

private lemma revenueCurve_affine (hb : 0 ≤ b) {q : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) 1) : revenueCurve (valueLaw fun q => b + m * q) q = b + m * q := by
  rw [revenueCurve, quantilePrice_affine hb hq]
  field_simp [hq.1.ne']
  ring

private lemma isRegular_affine (hb : 0 ≤ b) :
    IsRegular (valueLaw fun q => b + m * q) :=
  (affine_concave.subset Ioc_subset_Icc_self (convex_Ioc 0 1)).congr
    fun _ hq => (revenueCurve_affine hb hq).symm

private lemma nonneg_affine (hb : 0 ≤ b) (hbm : 0 ≤ b + m) :
    ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ revenueCurve (valueLaw fun q => b + m * q) x := fun x hx => by
  rw [revenueCurve_affine hb hx]; nlinarith [hx.1, hx.2]

private lemma limitAtZero_affine (hb : 0 ≤ b) (hbm : 0 ≤ b + m) :
    limitAtZero (revenueCurve (valueLaw fun q => b + m * q)) = b := by
  have h1 := tendsto_limitAtZero (isRegular_affine hb) (nonneg_affine hb hbm)
  have h2 : Tendsto (fun q : ℝ => b + m * q) (𝓝[>] 0) (𝓝 b) := by
    have : Tendsto (fun q : ℝ => b + m * q) (𝓝 0) (𝓝 (b + m * 0)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
  exact (revenueCurve_affine hb ⟨hq.1, hq.2.le⟩).symm

end Affine

/-! ### Point masses -/

section Dirac

private lemma acceptProb_dirac (c v : ℝ) :
    acceptProb (Measure.dirac c) v = if v ≤ c then 1 else 0 := by
  rw [acceptProb, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases h : v ≤ c
  · simp [h]
  · simp [h]

private lemma quantilePrice_dirac (c : ℝ) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    quantilePrice (Measure.dirac c) q = c := by
  have hs : {v | q ≤ acceptProb (Measure.dirac c) v} = Iic c := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic, acceptProb_dirac]
    split_ifs with hv
    · simp [hq.2, hv]
    · simp only [hv, iff_false, not_le]; exact hq.1
  rw [quantilePrice, hs, csSup_Iic]

private lemma isRegular_dirac (c : ℝ) : IsRegular (Measure.dirac c) := by
  have hl : ConcaveOn ℝ (Ioc (0 : ℝ) 1) (fun q : ℝ => c * q) :=
    (LinearMap.mulRight ℝ c).concaveOn (convex_Ioc 0 1) |>.congr fun q _ => by simp [mul_comm]
  refine hl.congr fun q hq => ?_
  change c * q = q * quantilePrice (Measure.dirac c) q
  rw [quantilePrice_dirac c hq, mul_comm]

/-- The point mass at `1`: right limit `0`, and every price above `1` earns nothing. -/
example : Tendsto (fun p => p * (Measure.dirac (1 : ℝ)).real (Ici p)) atTop (𝓝 0) := by
  have h := tendsto_mul_real_Ici_limitAtZero (μ := Measure.dirac (1 : ℝ))
    (by simp [Measure.dirac_apply']) (isRegular_dirac 1)
  have hl : limitAtZero (revenueCurve (Measure.dirac (1 : ℝ))) = 0 := by
    refine tendsto_nhds_unique (tendsto_limitAtZero (isRegular_dirac 1) fun q hq => ?_) ?_
    · change 0 ≤ q * quantilePrice _ q
      rw [quantilePrice_dirac 1 hq]; linarith [hq.1]
    · have h2 : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id.tendsto 0)
      refine h2.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
      change q = q * quantilePrice _ q
      rw [quantilePrice_dirac 1 ⟨hq.1, hq.2.le⟩, mul_one]
  rwa [hl] at h

/-- The point mass at `-1` is refused: it has mass below `0`, and its quantile at `q = 1` is
`-1`, so its raw curve is negative there. -/
example : (Measure.dirac (-1 : ℝ)) (Iio 0) ≠ 0 ∧
    quantilePrice (Measure.dirac (-1 : ℝ)) 1 = -1 ∧
      revenueCurve (Measure.dirac (-1 : ℝ)) 1 < 0 := by
  refine ⟨by simp [Measure.dirac_apply'], quantilePrice_dirac (-1) ⟨one_pos, le_rfl⟩, ?_⟩
  change 1 * quantilePrice (Measure.dirac (-1 : ℝ)) 1 < 0
  rw [quantilePrice_dirac (-1) ⟨one_pos, le_rfl⟩]; norm_num

end Dirac

/-! ### The equal-revenue and heavy-tailed laws -/

/-- The equal-revenue law of the curve `1 - q`. -/
private noncomputable abbrev er : Measure ℝ := valueLaw fun q => 1 + (-1) * q

/-- The heavy-tailed law of the curve `1 + 2q`. -/
private noncomputable abbrev up : Measure ℝ := valueLaw fun q => 1 + 2 * q

/-- Raw value `0`, right limit `1`. -/
example : revenueCurve er 0 = 0 ∧ limitAtZero (revenueCurve er) = 1 :=
  ⟨by simp [revenueCurve], limitAtZero_affine zero_le_one (by norm_num)⟩

/-- The equal-revenue law: `p · μ [p, ∞) = p/(p + 1) → 1`, through the public theorem; the
direct tail is `1/(p + 1)`. -/
example : Tendsto (fun p => p * er.real (Ici p)) atTop (𝓝 1) ∧
    ∀ p > (0 : ℝ), er.real (Ici p) = 1 / (p + 1) := by
  refine ⟨?_, fun p hp => ?_⟩
  · have h := tendsto_mul_real_Ici_limitAtZero (μ := er)
      (support_affine zero_le_one (by norm_num)) (isRegular_affine zero_le_one)
    rwa [limitAtZero_affine zero_le_one (by norm_num)] at h
  · have h := acceptProb_affine (m := -1) zero_le_one p
    simp only [show ¬ p ≤ 1 + -1 by linarith, ↓reduceIte, sub_neg_eq_add] at h
    exact h

/-- At every finite positive price the shifted law's expected receipt is strictly below the
limiting value `1`. A limit does not promise a finite price earning its value. -/
example (p : ℝ) (hp : 0 < p) : p * er.real (Ici p) < 1 := by
  have h := acceptProb_affine (m := -1) zero_le_one p
  simp only [show ¬ p ≤ 1 + -1 by linarith, ↓reduceIte, sub_neg_eq_add] at h
  change p * acceptProb er p < 1
  rw [show acceptProb er p = 1 / (p + 1) from h, mul_one_div]
  exact (div_lt_one (by linarith : 0 < p + 1)).2 (by linarith)

/-- Control: the high-price limit is not the raw value `0`. -/
example : ¬ Tendsto (fun p => p * er.real (Ici p)) atTop (𝓝 0) := by
  intro h0
  have h := tendsto_mul_real_Ici_limitAtZero (μ := er)
    (support_affine zero_le_one (by norm_num)) (isRegular_affine zero_le_one)
  rw [limitAtZero_affine zero_le_one (by norm_num)] at h
  exact one_ne_zero (tendsto_nhds_unique h h0)

/-- The heavy-tailed law `1 + 2q`: `μ [p, ∞) = 1/(p - 2)` for `p > 3`, and the limit is `1`. -/
example : Tendsto (fun p => p * up.real (Ici p)) atTop (𝓝 1) ∧
    ∀ p > (3 : ℝ), up.real (Ici p) = 1 / (p - 2) := by
  refine ⟨?_, fun p hp => ?_⟩
  · have h := tendsto_mul_real_Ici_limitAtZero (μ := up)
      (support_affine zero_le_one (by norm_num)) (isRegular_affine zero_le_one)
    rwa [limitAtZero_affine zero_le_one (by norm_num)] at h
  · have h := acceptProb_affine (m := 2) zero_le_one p
    simp only [show ¬ p ≤ 1 + 2 by linarith, ↓reduceIte] at h
    exact h

#print axioms tendsto_mul_real_Ici_limitAtZero
#print axioms exists_extension_valueLaw_eq

end MathlibExtTest.GameTheory.MechanismDesign.RegularHighPriceLimit
