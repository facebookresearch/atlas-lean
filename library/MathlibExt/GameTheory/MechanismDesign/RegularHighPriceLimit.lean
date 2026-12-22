/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RightSlopeIntegral
public import MathlibExt.GameTheory.MechanismDesign.ThresholdChordPricing
public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
import MathlibExt.GameTheory.MechanismDesign.SingleSamplePricing

@[expose] public section

/-! # The high-price limit of a regular law

Let `μ` be a probability law on `[0, ∞)` whose raw revenue curve
`revenueCurve μ q = q · quantilePrice μ q` is concave on `(0, 1]` (`IsRegular μ`). The raw
curve is `0` at `q = 0` by definition; its right limit `limitAtZero (revenueCurve μ)` need not
be `0`. This file shows:

* `exists_extension_valueLaw_eq`: the right limit together with the integral of the right slope
  extends the raw curve from `(0, 1)` to a continuous concave curve `f` on `[0, 1]` with
  `f 0 = limitAtZero (revenueCurve μ)`, and `μ` is the law `valueLaw f` of that curve;
* `tendsto_mul_real_Ici_limitAtZero`: the expected receipt of a posted price `p` to one buyer,
  `p · μ [p, ∞)`, tends to `limitAtZero (revenueCurve μ)` as `p → ∞`.

So the endpoint of the revenue curve in the sense of Jin, Lu, Qi, Tang and Xiao,
`r(0) = lim_{p→∞} p (1 - F(p))` with the left-continuous CDF `F(p) = μ [0, p)`, exists for every
such law and equals the right limit of the raw curve. Neither continuity at an endpoint nor an
attained monopoly price is assumed. This result requires no mass below zero. For instance, the
point mass at `-1` is excluded and has quantile price `-1` at `q = 1`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, §2.3 (the revenue-quantile curve and its endpoint).
-/

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

open RevenueCurveLaw (rightSlope quantileLaw valueLaw tendsto_mul_valueLaw_real_Ici)

/-- The point `(1 - t) * z + t / 2`, which moves from `z` toward `1 / 2` as `t` grows
from `0`. -/
noncomputable def towardHalf (z t : ℝ) : ℝ := (1 - t) * z + t / 2

/-- For `z ∈ [0, 1]` and `t ∈ (0, 1)`, `towardHalf z t` lies in `(0, 1)`. -/
theorem towardHalf_mem_Ioo {z t : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    towardHalf z t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hz0, hz1⟩ := hz
  obtain ⟨ht0, ht1⟩ := ht
  unfold towardHalf
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr ht1.le) hz0,
    mul_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr hz1)]

/-- If `f` is continuous on `[0, 1]` and `z ∈ [0, 1]`, then `f (towardHalf z t)` tends to
`f z` as `t` tends to `0` from the right. -/
theorem tendsto_comp_towardHalf {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 1)) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) : Tendsto (fun t => f (towardHalf z t)) (𝓝[>] 0) (𝓝 (f z)) := by
  have hc : Continuous (towardHalf z) := by unfold towardHalf; fun_prop
  have ht : Tendsto (towardHalf z) (𝓝[>] 0) (𝓝 z) := by
    have hh : Tendsto (towardHalf z) (𝓝[>] 0) (𝓝 (towardHalf z 0)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [towardHalf, sub_zero, one_mul, zero_div, add_zero] using hh
  exact (h z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht'
    exact Ioo_subset_Icc_self (towardHalf_mem_Ioo hz ht')⟩)

/-- A function continuous on `[0, 1]` and concave on `(0, 1)` is concave on `[0, 1]`. -/
theorem concaveOn_Icc_of_concaveOn_Ioo {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hi : ConcaveOn ℝ (Ioo 0 1) f) : ConcaveOn ℝ (Icc 0 1) f := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul] at *
  have hz : a * x + b * y ∈ Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  have he t : a * towardHalf x t + b * towardHalf y t = towardHalf (a * x + b * y) t := by
    unfold towardHalf
    linear_combination (t / 2) * hab
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.mul (tendsto_comp_towardHalf hc hx)).add
    (tendsto_const_nhds.mul (tendsto_comp_towardHalf hc hy))) (tendsto_comp_towardHalf hc hz)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  simpa only [smul_eq_mul, he] using
    hi.2 (towardHalf_mem_Ioo hx ht) (towardHalf_mem_Ioo hy ht) ha hb hab

/-- **Realizing a raw regular law by a continuous concave curve.** Let `μ` be a probability
law supported on `[0, ∞)` with raw curve `g = revenueCurve μ` concave on `(0, 1]`. There exists
a continuous concave `f` on `[0, 1]` with `f 0 = limitAtZero g`. It agrees with `g`
on `(0, 1)` and generates `μ` through `valueLaw`. The conclusion only requires agreement on the
open interval. The witness integrates the right slope of `g` starting from its right limit at zero.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §2.3 for the revenue-quantile curve.
This realization connects that convention to the library's raw curve. -/
theorem exists_extension_valueLaw_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iio 0) = 0) (hr : IsRegular μ) :
    ∃ f : ℝ → ℝ, ConcaveOn ℝ (Icc 0 1) f ∧ ContinuousOn f (Icc 0 1) ∧
      f 0 = limitAtZero (revenueCurve μ) ∧ EqOn (revenueCurve μ) f (Ioo 0 1) ∧
      valueLaw f = μ := by
  let g := revenueCurve μ
  have hn (q : ℝ) (hq : q ∈ Ioc (0 : ℝ) 1) : 0 ≤ g q :=
    mul_nonneg hq.1.le (quantilePrice_nonneg h0 hq.1 hq.2)
  let f := fun s : ℝ => limitAtZero g + ∫ q in (0 : ℝ)..s, rightSlope g q
  have hc : ContinuousOn f (Icc 0 1) := continuousOn_const.add
    (continuousOn_primitive_rightSlope hr hn)
  have he : EqOn g f (Ioo (0 : ℝ) 1) := fun _ hq =>
    eq_limitAtZero_add_integral hr hn hq.1 hq.2
  have hh : ConcaveOn ℝ (Icc 0 1) f := concaveOn_Icc_of_concaveOn_Ioo hc
    ((hr.subset Ioo_subset_Ioc_self (convex_Ioo 0 1)).congr he)
  have hmap : valueLaw f = μ := by
    unfold valueLaw quantileLaw
    rw [← map_quantilePrice_restrict_Ioc h0]
    apply Measure.map_congr
    change ∀ᵐ q ∂volume.restrict (Ioc (0 : ℝ) 1), f q / q = quantilePrice μ q
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (1 : ℝ))]
      with q hq hI
    rw [← he ⟨hI.1, lt_of_le_of_ne hI.2 hq⟩]
    change q * quantilePrice μ q / q = _
    exact mul_div_cancel_left₀ _ hI.1.ne'
  exact ⟨f, hh, hc, by simp [f, g], he, hmap⟩

/-- **The high-price limit of a regular law.** Let `μ` be a probability law on `[0, ∞)` whose raw
revenue curve is concave on `(0, 1]`. Then the expected receipt `p · μ [p, ∞)` of a posted price
`p` to one buyer tends to the right limit `limitAtZero (revenueCurve μ)` of the raw curve as
`p → ∞`. The raw value `revenueCurve μ 0 = 0` plays no role.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §2.3, where this limit defines the
endpoint `r(0)` of the revenue-quantile curve. -/
theorem tendsto_mul_real_Ici_limitAtZero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iio 0) = 0) (hr : IsRegular μ) :
    Tendsto (fun p => p * μ.real (Ici p)) atTop (𝓝 (limitAtZero (revenueCurve μ))) := by
  obtain ⟨f, hh, hc, hf0, -, hmap⟩ := exists_extension_valueLaw_eq h0 hr
  have hn (q : ℝ) (hq : q ∈ Ioc (0 : ℝ) 1) : 0 ≤ revenueCurve μ q :=
    mul_nonneg hq.1.le (quantilePrice_nonneg h0 hq.1 hq.2)
  have h := tendsto_mul_valueLaw_real_Ici hh hc (hf0 ▸ limitAtZero_nonneg hr hn)
  rwa [hmap, hf0] at h

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
