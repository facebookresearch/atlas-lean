/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CDF
public import MathlibExt.Probability.Distributions.Gumbel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Return levels of a generalized extreme-value block law -/

public section

open MeasureTheory Set Real Topology

namespace ProbabilityTheory

-- A flat part of a CDF cannot have the same height as an interior point at which the
-- CDF is locally injective. In particular, no convention about the endpoints is needed.
private lemma eq_of_mono_locally_inj {F : ℝ → ℝ} {U : Set ℝ} {x r : ℝ}
    (hm : Monotone F) (hu : U ∈ 𝓝 r) (hi : InjOn F U) (he : F x = F r) : x = r := by
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  have hr := hab (show r ∈ Ioo a b from ⟨ha, hb⟩)
  rcases lt_trichotomy x r with h | h | h
  · obtain ⟨y, hxy, hyr⟩ := exists_between (max_lt h ha)
    have hy := hab (show y ∈ Ioo a b from ⟨(le_max_right ..).trans_lt hxy, hyr.trans hb⟩)
    exact False.elim (hyr.ne (hi hy hr (le_antisymm (hm hyr.le)
      (he ▸ hm ((le_max_left ..).trans hxy.le)))))
  · exact h
  · obtain ⟨y, hry, hyx⟩ := exists_between (lt_min h hb)
    have hy := hab (show y ∈ Ioo a b from ⟨ha.trans hry, hyx.trans_le (min_le_right ..)⟩)
    exact False.elim (hry.ne (hi hr hy (le_antisymm (hm hry.le)
      (he ▸ hm (hyx.le.trans (min_le_left ..))))))

/-- **Computing a return level from a GEV block model.** Let a block maximum have law $P$ with
GEV location $\mu$, scale $\sigma>0$ and shape $\xi$. For a real period $T>1$, write
$w=-\log(1-1/T)$. Exactly one level $x$ has strict exceedance probability $P((x,\infty))=1/T$:
it is $\mu-\sigma\log w$ for $\xi=0$ and $\mu+\sigma(w^{-\xi}-1)/\xi$ otherwise.

Source: E. Gilleland and R. W. Katz, *extRemes 2.0: An Extreme Value Analysis Package in R*,
[equations (2)–(4), pp. 3–4](https://www.jstatsoft.org/article/view/v072i08/v72i08.pdf#page=3),
state the GEV return level using the reciprocal of $w$. Uniqueness from the interior CDF
formula alone is not stated there and is proved here. -/
theorem gev_exceedance_eq_iff_returnLevel (P : Measure ℝ) [IsProbabilityMeasure P]
    (μ σ ξ : ℝ) (hσ : 0 < σ)
    (hGEV : ∀ x : ℝ, let b := 1 + ξ * ((x - μ) / σ)
      0 < b → cdf P x = if ξ = 0 then gumbelCDF μ σ x else exp (-(b ^ (-1 / ξ))))
    (T : ℝ) (hT : 1 < T) (x : ℝ) :
    let w := -log (1 - 1 / T)
    P.real (Ioi x) = 1 / T ↔ x = if ξ = 0 then μ - σ * log w
      else μ + σ * (w ^ (-ξ) - 1) / ξ := by
  let q := 1 - 1 / T
  let w := -log q
  have hT₀ := zero_lt_one.trans hT
  have hq₀ : 0 < q := sub_pos.mpr ((div_lt_one hT₀).mpr hT)
  have hq₁ : q < 1 := sub_lt_self _ (one_div_pos.mpr hT₀)
  have hw : 0 < w := neg_pos.mpr (log_neg hq₀ hq₁)
  have htail : P.real (Ioi x) = 1 / T ↔ cdf P x = q := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, show P.real univ = 1 by simp, cdf_eq_real]
    dsimp [q]; constructor <;> intro h <;> linarith
  rw [htail]; by_cases hz : ξ = 0
  · subst ξ; simp only [ite_true]
    have h (y : ℝ) : cdf P y = gumbelCDF μ σ y := by simpa using hGEV y (by simp)
    change cdf P x = q ↔ x = gumbelQuantile μ σ q
    rw [h]; constructor
    · intro he; rw [← he, gumbelQuantile_gumbelCDF hσ.ne']
    · rintro rfl; exact gumbelCDF_gumbelQuantile hσ.ne' hq₀ hq₁
  · let b := fun y ↦ 1 + ξ * ((y - μ) / σ)
    let r := μ + σ * (w ^ (-ξ) - 1) / ξ
    have br : b r = w ^ (-ξ) := by dsimp [b, r]; field_simp; ring
    have hr : 0 < b r := br ▸ rpow_pos_of_pos hw _
    have inside (y : ℝ) (hy : 0 < b y) : cdf P y = exp (-((b y) ^ (-1 / ξ))) := by
      simpa only [ite_eq_right hz] using hGEV y hy
    have hval : cdf P r = q := by
      rw [inside r hr, br, ← rpow_mul hw.le, show -ξ * (-1 / ξ) = 1 by field_simp, rpow_one]
      simpa only [w, neg_neg] using exp_log hq₀
    have hi : InjOn (cdf P) {y | 0 < b y} := by
      intro a ha d hd e; rw [inside a ha, inside d hd] at e
      have h := (rpow_left_inj (le_of_lt ha) (le_of_lt hd) (div_ne_zero (by norm_num) hz)).mp
        (neg_injective (exp_injective e))
      have he := mul_left_cancel₀ hz (add_left_cancel h)
      exact sub_left_inj.mp ((div_left_inj₀ hσ.ne').mp he)
    simp only [ite_eq_right hz]; change cdf P x = q ↔ x = r
    rw [← hval]; refine ⟨eq_of_mono_locally_inj (monotone_cdf P) ?_ hi, fun e ↦ congrArg _ e⟩
    exact (isOpen_lt continuous_const (show Continuous b by dsimp [b]; fun_prop)).mem_nhds hr

end ProbabilityTheory
