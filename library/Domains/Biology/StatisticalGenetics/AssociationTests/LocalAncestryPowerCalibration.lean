/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.ChiSquareCriticalValue
public import MathlibExt.Probability.Distributions.ChiSquareMedian
import MathlibExt.Probability.CdfContinuityPoints
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical calibration of local-ancestry interaction power

We enclose the critical values and the noncentralities for the marker counts in Figure 2 of
Aschard, Gusev, Brown and Pasaniuc (2015). All comparisons use rational arithmetic with an
integrated exponential-series remainder; the small tail probabilities are not rounded to zero.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped Interval

namespace Domains.Biology.StatisticalGenetics.LocalAncestryInteraction

/-- The CDF of the standard normal law.

Sources: Aschard et al. (2015), Methods, equation (8), one-degree Gaussian reference. -/
private noncomputable abbrev Φ := cdf (gaussianReal 0 1)

/-- Integral from zero to `x` of the first `n` terms of the exponential series for `exp(-t²/2)`.

Sources: integrated Taylor formula, derived here to evaluate Aschard et al. (2015), equation (8). -/
private def polyArea (n : ℕ) (x : ℚ) : ℚ :=
  ∑ k ∈ Finset.range n, ((-1 / 2 : ℚ) ^ k / k.factorial) * x ^ (2 * k + 1) / (2 * k + 1)

/-- Uniform Taylor remainder `2(x²/2)ⁿ/n!` times the interval length `x`.

Sources: Mathlib's `Complex.exp_bound'`, integrated here for Aschard et al. (2015), equation (8). -/
private def areaError (n : ℕ) (x : ℚ) : ℚ := (x ^ 2 / 2) ^ n / n.factorial * 2 * x

private theorem cdf_area_error (n : ℕ) (x : ℚ) (hx : 0 ≤ x)
    (hn : x ^ 2 ≤ n + 1) :
    |(Φ x - 1 / 2) * √(2 * π) - (polyArea n x : ℝ)| ≤ (areaError n x : ℝ) := by
  let p := fun t : ℝ ↦ ∑ k ∈ Finset.range n, ((-1 / 2 : ℝ) ^ k / k.factorial) * t ^ (2 * k)
  have hpc : Continuous p := by dsimp [p]; fun_prop
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hn' : (x : ℝ) ^ 2 ≤ (n : ℝ) + 1 := by exact_mod_cast hn
  have hp : (∫ t in (0 : ℝ)..x, p t) = (polyArea n x : ℝ) := by
    dsimp only [p, polyArea]
    rw [intervalIntegral.integral_finsetSum
      (fun i _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp
    ring
  have hpdf : (∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 t) = Φ x - 1 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_stdNormal_cdf t)]
    · rw [cdf_gaussianReal_zero]
    · have hcont : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
      exact hcont.intervalIntegrable _ _
  have hnorm : (Φ x - 1 / 2) * √(2 * π) = ∫ t in (0 : ℝ)..x, exp (-t ^ 2 / 2) := by
    have he (t : ℝ) : gaussianPDFReal 0 1 t = (√(2 * π))⁻¹ * exp (-t ^ 2 / 2) := by
      simp [gaussianPDFReal]
    simp_rw [he] at hpdf
    rw [intervalIntegral.integral_const_mul] at hpdf
    rw [← hpdf]
    field_simp
  rw [hnorm, ← hp, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hpc.intervalIntegrable _ _)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (x : ℝ))
    (f := fun t : ℝ ↦ exp (-t ^ 2 / 2) - p t) (C := ((x : ℝ) ^ 2 / 2) ^ n / n.factorial * 2) <| by
    intro t ht
    rw [uIoc_of_le hx'] at ht
    have ht2 : t ^ 2 ≤ (x : ℝ) ^ 2 := by nlinarith [ht.2, ht.1, sq_nonneg ((x : ℝ) - t)]
    let z := -t ^ 2 / 2
    have hz : |z| = t ^ 2 / 2 := by
      dsimp only [z]
      rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg t), abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    have hrat : |z| / (n.succ : ℝ) ≤ 1 / 2 := by
      rw [hz, div_le_iff₀ (by positivity)]
      push_cast
      linarith
    have he : |exp z - ∑ k ∈ Finset.range n, z ^ k / k.factorial| ≤ |z| ^ n / n.factorial * 2 := by
      have hc : ‖(z : ℂ)‖ / n.succ ≤ 1 / 2 := by exact_mod_cast hrat
      convert Complex.exp_bound' hc using 1 <;> norm_cast
    have hs : (∑ k ∈ Finset.range n, z ^ k / k.factorial) = p t := by
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [z]
      rw [show -t ^ 2 / 2 = (-1 / 2 : ℝ) * t ^ 2 by ring, mul_pow, pow_mul]
      ring
    rw [hs, hz] at he
    rw [Real.norm_eq_abs]
    exact he.trans (by gcongr)
  simpa [Real.norm_eq_abs, abs_of_nonneg hx', areaError] using h

private theorem cdf_cert (n : ℕ) (x l u : ℚ) (hx : 0 ≤ x) (hn : x ^ 2 ≤ n + 1)
    (hl : 1 / 2 ≤ l) (hu : 1 / 2 ≤ u)
    (hlo : (l - 1 / 2) * 2.50662827463100050243 < polyArea n x - areaError n x)
    (hhi : polyArea n x + areaError n x < (u - 1 / 2) * 2.50662827463100050240) :
    (l : ℝ) < Φ x ∧ Φ x < u := by
  have h := abs_le.1 (cdf_area_error n x hx hn)
  have hL := Rat.cast_lt (K := ℝ) |>.2 hlo
  have hU := Rat.cast_lt (K := ℝ) |>.2 hhi
  have hl' := Rat.cast_le (K := ℝ) |>.2 hl
  have hu' := Rat.cast_le (K := ℝ) |>.2 hu
  push_cast at hL hU hl' hu'
  norm_num at hL hU hl' hu'
  have hπL : 2.50662827463100050240 < √(2 * π) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_d20]
  have hπU : √(2 * π) < 2.50662827463100050243 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d20]
  have hp : 0 < √(2 * π) := by positivity
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hπU.le (sub_nonneg.2 hl')
    have hh : ((l : ℝ) - 1 / 2) * √(2 * π) < (Φ x - 1 / 2) * √(2 * π) := by linarith
    linarith [(lt_of_mul_lt_mul_right hh hp.le)]
  · have hmul := mul_le_mul_of_nonneg_left hπL.le (sub_nonneg.2 hu')
    have hh : (Φ x - 1 / 2) * √(2 * π) < ((u : ℝ) - 1 / 2) * √(2 * π) := by linarith
    linarith [(lt_of_mul_lt_mul_right hh hp.le)]

private theorem critical_bracket {p a b : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (hl : Φ a < 1 - p / 2) (hu : 1 - p / 2 < Φ b) :
    a < √(chiSquareCriticalValue 1 p) ∧ √(chiSquareCriticalValue 1 p) ≤ b := by
  have : IsProbabilityMeasure (chiSquareMeasure 1) := isProbabilityMeasure_chiSquareMeasure one_pos
  have hp' : 1 - p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hc (x : ℝ) (hx : 0 ≤ x) : cdf (chiSquareMeasure 1) (x ^ 2) = 2 * Φ x - 1 := by
    rw [cdf_chiSquareMeasure_one (sq_nonneg _), Real.sqrt_sq hx]
  have hlo : a ^ 2 < chiSquareCriticalValue 1 p := by
    by_contra! h
    have hh := (cdfQuantile_le_iff _ hp').1 h
    rw [hc _ ha.le] at hh
    linarith
  have hhi : chiSquareCriticalValue 1 p ≤ b ^ 2 := by
    apply (cdfQuantile_le_iff _ hp').2
    rw [hc _ hb.le]
    linarith
  exact ⟨(Real.lt_sqrt ha.le).2 hlo, (Real.sqrt_le_left hb.le).2 hhi⟩

private theorem scanCut (n pairs : ℕ) (a b : ℚ)
    (hm : 0 < pairs := by decide +kernel) (ha : 0 < a := by decide +kernel)
    (hb : 0 < b := by decide +kernel) (hna : a ^ 2 ≤ n + 1 := by decide +kernel)
    (hnb : b ^ 2 ≤ n + 1 := by decide +kernel)
    (h₁ : 0 < polyArea n a - areaError n a := by decide +kernel)
    (h₂ : polyArea n a + areaError n a <
      (1 - 0.05 / (pairs : ℚ) / 2 - 1 / 2) * 2.50662827463100050240 := by decide +kernel)
    (h₃ : (1 - 0.05 / (pairs : ℚ) / 2 - 1 / 2) * 2.50662827463100050243 <
      polyArea n b - areaError n b := by decide +kernel)
    (h₄ : polyArea n b + areaError n b < (1 - 1 / 2) * 2.50662827463100050240 :=
      by decide +kernel) :
    let p := (0.05 : ℝ) / pairs
    (a : ℝ) < √(chiSquareCriticalValue 1 p) ∧ √(chiSquareCriticalValue 1 p) ≤ b := by
  have hm' : (1 : ℚ) ≤ pairs := by exact_mod_cast hm
  have hp : (0.05 : ℚ) / pairs ∈ Ioo (0 : ℚ) 1 :=
    ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩
  have hhalf : (1 / 2 : ℚ) ≤ 1 - 0.05 / pairs / 2 := by linarith [hp.2]
  have hL := (cdf_cert n a (1 / 2) _ ha.le hna le_rfl hhalf (by simpa using h₁) h₂).2
  have hU := (cdf_cert n b _ 1 hb.le hnb hhalf (by norm_num) h₃ h₄).1
  have hmr : (1 : ℝ) ≤ pairs := by exact_mod_cast hm
  have hpR : (0.05 : ℝ) / pairs ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩
  apply critical_bracket hpR (by exact_mod_cast ha) (by exact_mod_cast hb)
  · simpa using hL
  · simpa using hU

private theorem shifted_tail {c : ℝ} (hc : 0 ≤ c) (d : ℝ) :
    1 - cdf ((gaussianReal d 1).map (fun x : ℝ ↦ x ^ 2)) c = Φ (d - √c) + Φ (-√c - d) := by
  have := nullSingletonClass_gaussianReal (μ := d) (one_ne_zero : (1 : NNReal) ≠ 0)
  have : IsProbabilityMeasure ((gaussianReal d 1).map (fun x : ℝ ↦ x ^ 2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hpre : (fun x : ℝ ↦ x ^ 2) ⁻¹' Iic c = Icc (-√c) √c := by
    ext x
    exact Real.sq_le hc
  have hcd (x : ℝ) : cdf (gaussianReal d 1) x = Φ (x - d) := by
    simpa using cdf_gaussianReal_eq_std d x (one_ne_zero : (1 : NNReal) ≠ 0)
  rw [cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic, hpre,
    ← measureReal_congr Ioc_ae_eq_Icc, measureReal_def,
    MathlibExt.Probability.CdfContinuityPoints.measure_Ioc_eq_ofReal_cdf,
    ENNReal.toReal_ofReal (sub_nonneg.2 (monotone_cdf _ (by linarith [sqrt_nonneg c]))), hcd, hcd]
  have hs := cdf_gaussianReal_neg (d - √c)
  rw [neg_sub] at hs
  change Φ (√c - d) = 1 - Φ (d - √c) at hs
  linarith

private theorem shift_at_eighty {p lo hi : ℝ} (hp : p ∈ Ioo (0 : ℝ) 0.0001) (hlo : 0 < lo)
    (hc : lo < √(chiSquareCriticalValue 1 p) ∧ √(chiSquareCriticalValue 1 p) ≤ hi) :
    let W := fun d : ℝ ↦ 1 - cdf ((gaussianReal d 1).map (fun x : ℝ ↦ x ^ 2))
      (chiSquareCriticalValue 1 p)
    (∃ d, 0 ≤ d ∧ W d = 0.8) ∧ ∀ d, 0 ≤ d → W d = 0.8 → lo + 0.838 < d ∧ d < hi + 0.849 := by
  let c := chiSquareCriticalValue 1 p
  let a := √c
  have ha : 0 < a := hlo.trans hc.1
  have hcp : 0 ≤ c := (Real.sqrt_pos.1 ha).le
  have hl : Φ 0.838 < 0.7991 := by
    have h := (cdf_cert 10 0.838 (1 / 2) 0.7991
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)).2
    norm_num at h ⊢
    exact h
  have hu : 0.8 < Φ 0.849 := by
    have h := (cdf_cert 10 0.849 0.8 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)).1
    norm_num at h ⊢
    exact h
  have : IsProbabilityMeasure (chiSquareMeasure 1) := isProbabilityMeasure_chiSquareMeasure one_pos
  have hp' : 1 - p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hsize := cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_chiSquareMeasure one_pos) hp'
  change cdf (chiSquareMeasure 1) c = 1 - p at hsize
  rw [cdf_chiSquareMeasure_one hcp] at hsize
  change 2 * Φ a - 1 = 1 - p at hsize
  have hneg : Φ (-a) = 1 - Φ a := cdf_gaussianReal_neg a
  have hm : Monotone Φ := monotone_cdf _
  let f := fun d : ℝ ↦ Φ (d - a) + Φ (-a - d)
  have hcont : Continuous Φ := continuous_cdf_gaussianReal 0 one_ne_zero
  have hf : Continuous f := (hcont.comp (continuous_id.sub continuous_const)).add
    (hcont.comp (continuous_const.sub continuous_id))
  have hsmall (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ a + 0.838) : f d < 0.8 := by
    have h₁ := hm (show d - a ≤ 0.838 by linarith)
    have h₂ := hm (show -a - d ≤ -a by linarith)
    dsimp only [f]
    linarith [hp.2]
  have hlarge (d : ℝ) (hd : a + 0.849 ≤ d) : 0.8 < f d := by
    have h := hm (show 0.849 ≤ d - a by linarith)
    dsimp only [f]
    linarith [show 0 ≤ Φ (-a - d) from cdf_nonneg _ _]
  dsimp only
  have htail (d : ℝ) : 1 - cdf ((gaussianReal d 1).map (fun x : ℝ ↦ x ^ 2))
      (chiSquareCriticalValue 1 p) = f d := shifted_tail hcp d
  simp only [htail]
  constructor
  · obtain ⟨d, hd, hfd⟩ := intermediate_value_Icc (f := f) (a := 0) (b := a + 1)
      (by linarith) hf.continuousOn ⟨(hsmall 0 le_rfl (by linarith)).le,
        (hlarge (a + 1) (by linarith)).le⟩
    exact ⟨d, hd.1, hfd⟩
  · intro d hd he
    change f d = 0.8 at he
    constructor
    · by_contra! h
      have := hsmall d hd (by linarith [show lo < a from hc.1])
      linarith
    · by_contra! h
      have := hlarge d (by linarith [show a ≤ hi from hc.2])
      linarith

private theorem noncentrality_bracket {p a b L U : ℝ} (hp : p ∈ Ioo (0 : ℝ) 0.0001)
    (ha : 0 < a) (hc : a < √(chiSquareCriticalValue 1 p) ∧ √(chiSquareCriticalValue 1 p) ≤ b)
    (hL : L ≤ (a + 0.838) ^ 2) (hU : (b + 0.849) ^ 2 ≤ U) :
    let pow := fun S : ℝ ↦ 1 - cdf ((gaussianReal (√S) 1).map (fun x : ℝ ↦ x ^ 2))
      (chiSquareCriticalValue 1 p)
    (∃ S ∈ Ioo L U, pow S = 0.8) ∧ ∀ S, 0 ≤ S → pow S = 0.8 → S ∈ Ioo L U := by
  obtain ⟨⟨d, hd, hfd⟩, h⟩ := shift_at_eighty hp ha hc
  have hs (t : ℝ) (ht : 0 ≤ t) (hlo : a + 0.838 < t) (hhi : t < b + 0.849) :
      t ^ 2 ∈ Ioo L U := ⟨hL.trans_lt (sq_lt_sq' (by linarith) hlo),
      (sq_lt_sq' (by linarith) hhi).trans_le hU⟩
  dsimp only
  constructor
  · obtain ⟨h₁, h₂⟩ := h d hd hfd
    exact ⟨d ^ 2, hs d hd h₁ h₂, by rwa [sqrt_sq hd]⟩
  · intro S hS he
    obtain ⟨h₁, h₂⟩ := h (√S) (sqrt_nonneg S) he
    simpa [sq_sqrt hS] using hs (√S) (sqrt_nonneg _) h₁ h₂

/-- **Noncentralities for 80% power at 5% family level.** In the one-degree noncentral
chi-square reference experiment, correct by `choose(m,2)` for each scan. A nonnegative
noncentrality attaining 80% power exists for each marker count; every such noncentrality is
between `37.5` and `38.5` for 1,000 ancestry segments, `68` and `69` for one million tag SNPs,
and `81.5` and `82.5` for twenty million sequence variants.

Sources: Aschard et al. (2015), Methods, equation (8) and the paragraph following it, and
Figure 2 (marker counts, family level and target power); interval bounds derived here. -/
public theorem eightyPercent_scan_noncentralities :
    let bracket := fun (m : ℕ) (L U : ℝ) ↦
      let pow := fun S : ℝ ↦ 1 - cdf ((gaussianReal (√S) 1).map (fun x : ℝ ↦ x ^ 2))
        (chiSquareCriticalValue 1 ((0.05 : ℝ) / m.choose 2))
      (∃ S ∈ Ioo L U, pow S = 0.8) ∧ ∀ S, 0 ≤ S → pow S = 0.8 → S ∈ Ioo L U
    bracket 1000 37.5 38.5 ∧ bracket 1000000 68 69 ∧ bracket 20000000 81.5 82.5 := by
  dsimp only
  norm_num only [Nat.choose_two_right, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · have h := scanCut 95 499500 5.32 5.34
    have hh := noncentrality_bracket (p := 0.05 / 499500) (a := 5.32) (b := 5.34)
      (L := 37.5) (U := 38.5) (by norm_num) (by norm_num) (by norm_num at h ⊢; exact h)
      (by norm_num) (by norm_num)
    norm_num at hh ⊢
    exact hh
  · have h := scanCut 160 499999500000 7.43 7.45
    have hh := noncentrality_bracket (p := 0.05 / 499999500000) (a := 7.43) (b := 7.45)
      (L := 68) (U := 69) (by norm_num) (by norm_num) (by norm_num at h ⊢; exact h)
      (by norm_num) (by norm_num)
    norm_num at hh ⊢
    exact hh
  · have h := scanCut 160 199999990000000 8.19 8.2
    have hh := noncentrality_bracket (p := 0.05 / 199999990000000) (a := 8.19) (b := 8.2)
      (L := 81.5) (U := 82.5) (by norm_num) (by norm_num) (by norm_num at h ⊢; exact h)
      (by norm_num) (by norm_num)
    norm_num at hh ⊢
    exact hh

/-- **Break-even tagging in the 80%-power comparison.** Suppose the three nonnegative
noncentralities give 80% power at the pair-corrected 5% thresholds for the source's marker
counts. With sample size treated continuously and the same direct signal per individual,
an ancestry scan with nonzero product correlation `r` needs less sample than the direct scan
exactly when `r² > S_L / S_S`. This ratio is between `0.45` and `0.69²`; similarly
`S_L / S_G < 0.76²`. Thus the figure's comparisons at `0.7` and `0.8` are not necessary lower
bounds on the correlations when comparing at a common target power.

Sources: Aschard et al. (2015), Results, “Testing for interaction under a single causal variant
per locus assumption”, Figure 2 and Methods, equations (5)–(8); bounds derived here. -/
public theorem eightyPercent_tagging_breakEven {L G S : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G) (hS : 0 ≤ S) :
    let pow := fun (m : ℕ) (s : ℝ) ↦ 1 - cdf ((gaussianReal (√s) 1).map (fun x : ℝ ↦ x ^ 2))
      (chiSquareCriticalValue 1 ((0.05 : ℝ) / m.choose 2))
    pow 1000 L = 0.8 → pow 1000000 G = 0.8 → pow 20000000 S = 0.8 →
      0.45 < L / S ∧ L / S < 0.69 ^ 2 ∧ L / G < 0.76 ^ 2 ∧
        ∀ r : ℝ, r ≠ 0 → (L / r ^ 2 < S ↔ L / S < r ^ 2) := by
  intro pow h₁ h₂ h₃
  obtain ⟨hl, hg, hs⟩ := eightyPercent_scan_noncentralities
  have bl := hl.2 _ hL h₁
  have bg := hg.2 _ hG h₂
  have bs := hs.2 _ hS h₃
  have hsp : 0 < S := by linarith [bs.1]
  have hgp : 0 < G := by linarith [bg.1]
  refine ⟨(lt_div_iff₀ hsp).2 ?_, (div_lt_iff₀ hsp).2 ?_, (div_lt_iff₀ hgp).2 ?_, ?_⟩
  · linarith [bl.1, bs.2]
  · nlinarith [bl.2, bs.1]
  · nlinarith [bl.2, bg.1]
  · intro r hr
    rw [div_lt_iff₀ (sq_pos_of_ne_zero hr), div_lt_iff₀ hsp, mul_comm S]

end Domains.Biology.StatisticalGenetics.LocalAncestryInteraction
