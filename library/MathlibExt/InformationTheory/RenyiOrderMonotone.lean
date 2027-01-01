/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.RenyiDivergence

/-!
# The Rényi divergence is nondecreasing in its order

For probability measures `μ` and `ν` and orders `1 < α ≤ β`,
`renyiDiv μ ν α ≤ renyiDiv μ ν β` (`renyiDiv_le_renyiDiv_of_order_le`), for the measure-level
Rényi divergence of `RenyiDivergence.lean`. The orders `α ≤ 1`, where `renyiDiv` is `⊤` by that
file's convention, are excluded. Without absolute continuity both sides are `⊤`. For probability
mass functions the statement applies to their measures `p.toMeasure` and `q.toMeasure` (see the
tests); by `CountableRenyiDivergence.lean` their moment is a sum over points, which under support
inclusion is `∑ x, p x ^ α * q x ^ (1 - α)`.

## Implementation notes

Write `r = ∂μ/∂ν` and `s = (α - 1) / (β - 1) ∈ (0, 1)` when `α < β`. Since
`α = (1 - s) * 1 + s * β`, Hölder's inequality with exponents `1 / (1 - s)` and `1 / s`
(`ENNReal.lintegral_mul_le_Lp_mul_Lq`) applied to `r ^ (1 - s)` and `r ^ (s * β)` gives
`∫⁻ r ^ α ∂ν ≤ (∫⁻ r ∂ν) ^ (1 - s) * (∫⁻ r ^ β ∂ν) ^ s`, and `∫⁻ r ∂ν = μ univ = 1`. So the
moments satisfy `M_α ≤ M_β ^ s`. Both are at least `1` (`one_le_renyiMoment`), so when `M_β` is
finite the logarithms are real and `log M_α / (α - 1) ≤ s * log M_β / (α - 1) = log M_β / (β - 1)`.

## References

* T. van Erven and P. Harremoës, *Rényi Divergence and Kullback–Leibler Divergence*, IEEE
  Transactions on Information Theory, 2014 (not read; unverified), as background.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.InformationTheory.RenyiDivergence

-- The moments at two orders `1 < α < β`: `M_α ≤ M_β ^ ((α - 1) / (β - 1))`, by Hölder's
-- inequality, when `μ ≪ ν` and `μ` is a probability measure.
private theorem renyiMoment_le_rpow {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) {α β : ℝ} (hα : 1 < α)
    (hαβ : α < β) :
    renyiMoment μ ν α ≤ renyiMoment μ ν β ^ ((α - 1) / (β - 1)) := by
  have hβ : 1 < β := hα.trans hαβ
  set s := (α - 1) / (β - 1) with hs_def
  have hb : 0 < β - 1 := by linarith
  have hs0 : 0 < s := div_pos (by linarith) hb
  have hs1 : s < 1 := (div_lt_one hb).2 (by linarith)
  rw [renyiMoment_of_ac hμν hα, renyiMoment_of_ac hμν hβ]
  set r := μ.rnDeriv ν
  have hr : Measurable r := Measure.measurable_rnDeriv μ ν
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (Real.HolderConjugate.one_sub_inv_inv hs0 hs1)
    (hr.pow_const (1 - s)).aemeasurable (hr.pow_const (s * β)).aemeasurable
  have e1 : ∀ x, (r x ^ (1 - s)) * r x ^ (s * β) = r x ^ α := fun x => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by positivity)]
    congr 1
    rw [hs_def]
    field_simp
    ring
  have e2 : ∀ x, (r x ^ (1 - s)) ^ (1 - s)⁻¹ = r x := fun x => by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (by linarith), ENNReal.rpow_one]
  have e3 : ∀ x, (r x ^ (s * β)) ^ s⁻¹ = r x ^ β := fun x => by
    rw [← ENNReal.rpow_mul, mul_comm s β, mul_assoc, mul_inv_cancel₀ hs0.ne', mul_one]
  simp only [Pi.mul_apply, e1, e2, e3, one_div, inv_inv] at h
  rw [Measure.lintegral_rnDeriv hμν, measure_univ, ENNReal.one_rpow, one_mul] at h
  exact h

/-- **The Rényi divergence is nondecreasing in its order.** Let $\mu$ and $\nu$ be probability
measures on a measurable space and, for an order $\alpha > 1$, let
$D_\alpha(\mu \,\|\, \nu) = \frac{1}{\alpha - 1} \log \int (d\mu/d\nu)^\alpha \, d\nu$ when $\mu$
is absolutely continuous with respect to $\nu$, with the natural logarithm, the value $+\infty$
when the integral is infinite, and $D_\alpha(\mu \,\|\, \nu) = +\infty$ when $\mu$ is not
absolutely continuous with respect to $\nu$. Then for all orders $1 < \alpha \le \beta$,
$$D_\alpha(\mu \,\|\, \nu) \le D_\beta(\mu \,\|\, \nu).$$

Source: derived here. Background: T. van Erven and P. Harremoës, *Rényi Divergence and
Kullback–Leibler Divergence*, IEEE Transactions on Information Theory, 2014 (not read;
unverified). -/
theorem renyiDiv_le_renyiDiv_of_order_le {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α β : ℝ} (hα : 1 < α) (hαβ : α ≤ β) :
    renyiDiv μ ν α ≤ renyiDiv μ ν β := by
  rcases hαβ.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hβ : 1 < β := hα.trans hlt
  by_cases hμν : μ ≪ ν
  swap
  · rw [renyiDiv_of_not_ac hμν, renyiDiv_of_not_ac hμν]
  have hmom := renyiMoment_le_rpow hμν hα hlt
  set s := (α - 1) / (β - 1) with hs_def
  have ha : 0 < α - 1 := by linarith
  have hb : 0 < β - 1 := by linarith
  have hs0 : 0 < s := div_pos ha hb
  -- an infinite moment at order `β` gives `D_β = ⊤`
  by_cases htop : renyiMoment μ ν β = ∞
  · rw [renyiDiv_of_one_lt hβ, htop, ENNReal.log_top,
      EReal.coe_mul_top_of_pos (inv_pos.mpr hb)]
    exact le_top
  -- otherwise both moments are finite and at least `1`
  have h1α := one_le_renyiMoment μ ν hα
  have h1β := one_le_renyiMoment μ ν hβ
  have hαtop : renyiMoment μ ν α ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hs0.le htop) hmom
  set a := (renyiMoment μ ν α).toReal with ha_def
  set b := (renyiMoment μ ν β).toReal with hb_def
  have hAa : renyiMoment μ ν α = ENNReal.ofReal a := (ENNReal.ofReal_toReal hαtop).symm
  have hBb : renyiMoment μ ν β = ENNReal.ofReal b := (ENNReal.ofReal_toReal htop).symm
  have ha1 : 1 ≤ a := by
    have := ENNReal.toReal_mono hαtop h1α
    rwa [ENNReal.toReal_one] at this
  have hb1 : 1 ≤ b := by
    have := ENNReal.toReal_mono htop h1β
    rwa [ENNReal.toReal_one] at this
  rw [renyiDiv_eq_of_renyiMoment_eq_ofReal hα (by linarith) hAa,
    renyiDiv_eq_of_renyiMoment_eq_ofReal hβ (by linarith) hBb, EReal.coe_le_coe_iff]
  -- the real inequality `a ≤ b ^ s`, then logarithms
  have hab : a ≤ b ^ s := by
    have h := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hs0.le htop) hmom
    rwa [← ENNReal.toReal_rpow] at h
  have hlog : Real.log a ≤ s * Real.log b := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by linarith) hab
  rw [div_le_div_iff₀ ha hb]
  have e : s * Real.log b * (β - 1) = Real.log b * (α - 1) := by
    rw [hs_def]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right hlog hb.le]

end MathlibExt.InformationTheory.RenyiDivergence
