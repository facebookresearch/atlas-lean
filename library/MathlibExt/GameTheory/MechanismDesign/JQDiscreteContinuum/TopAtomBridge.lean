/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.DiminishBuyer
public import MathlibExt.GameTheory.MechanismDesign.JQDiminishTop

@[expose] public section

/-! # Lemma 20 for a DIMINISH step at the top atom (`v = ū`)

`JQTopAtom.diminishTop_data` builds the new buyer when the monopoly price is the support top
(positive-denominator case `e^{-∆} λ - (1 - e^{-∆}) > 0`). This file joins it with Lemma 20:
`lemma20_E1_top` is (E1) for that actual step, with Lemmas 21 and 22 consumed. The update of the
monopoly quantile, `1 - q̄ = diminishCDF ∆ ū (1 - q)`, is derived here from the closed form that
`diminishTop_data` states.

The vanishing case `e^{-∆} λ = 1 - e^{-∆}` is not covered: the source removes the buyer, while the
odds formula divides by zero (`JQTopAtom.topOdds_eq_zero_of_residual_eq_zero`). It needs buyer
removal in the
SUBROUTINE induction.
-/

open Real Set MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant
open OddsCurve (odds curveOfOdds OddsData)

/-- Given iteration parameters `1 < vs ≤ U ≤ γs`, `1 < γ' < γ ≤ γs`, `R γ' = R γ + D`, `0 ≤ D ≤
Ds = (vs - 1) / (3 * γs^2) * κ * δs`, `0 < δs ≤ 1 / 2`, `0 < κ ≤ 1`, slack `R γ + log (1 + U *
sellQuantile r U / (1 - sellQuantile r U)) ≤ R U - δs`, other buyers `ρ i` with `virtualCDF (ρ
i) 1 = 1 - qo i` and `qo i ≤ qs i ≤ 1` for `i ∈ s` and `κ ≤ ∏ i ∈ s, (1 - qs i)`, old buyer `r`
concave and continuous on `[0, 1]` with `r(0) = 0`, maximized at `sellQuantile r U`, `1 ≤
rightSlope r u` for `u ∈ (0, sellQuantile r U)`, `rightSlope r ≤ γ` on `(0, 1)`, `1 < U ≤ γ`,
`lam > 0`, `exp (-D) * lam - (1 - exp (-D)) > 0`, `odds r p = p / lam` on `(0, U]`, support-top
data `(u', φu, Fu)` with `1 < u' ≤ γ'`, `1 ≤ φu ≤ u'`, `0 < Fu ≤ 1`, `pricingPotential (fun _ =>
Fu) u' ≤ D`, `∫ x in φu..γ, (1 - virtualCDF r x) ≤ (u' - φu) * (1 - Fu)`, and for every `y ∈ [1,
φu)` witnesses `p, φ', Fp, Fp'` satisfying `vs ≤ p ≤ γ'`, `y ≤ φ' ≤ γ`, `0 < Fp ≤ 1`, `Fp' = p *
Fp / (p * exp (-D) + (p - 1) * Fp * (1 - exp (-D)))`, `(γ - y) - (p - y) * (1 - Fp) ≤ ∫ x in
y..γ, virtualCDF r x`, `virtualCDF (diminishCurve r D U) x ≤ Fp'` on `(y, φ')`, `∫ x in φ'..γ,
virtualCDF (diminishCurve r D U) x ≤ (γ - φ') - (p - φ') * (1 - Fp')`, and `R γ + log (1 + p *
(1 - Fp) / Fp) ≤ R p - δs`, proves `∫ x in γ'..γ, (exp (-Q x) - exp (-Q γ')) ≤ ∫ x in 1..γ, (∏ i
∈ s, virtualCDF (ρ i) x) * (virtualCDF r x * exp (-Q γ) - virtualCDF (diminishCurve r D U) x *
exp (-Q γ'))`. -/
theorem lemma20_E1_top {ι : Type*} (s : Finset ι) (ρ : ι → ℝ → ℝ) {qo qs : ι → ℝ}
    {r : ℝ → ℝ} {κ γs Ds δs vs γ γ' D lam U u' φu Fu : ℝ}
    (hvs : 1 < vs) (hvv : vs ≤ U) (hvγs : U ≤ γs) (hγ' : 1 < γ') (hγ'γ : γ' < γ)
    (hγ : γ ≤ γs) (hR : R γ' = R γ + D) (hD0 : 0 ≤ D) (hDs : D ≤ Ds) (hδ0 : 0 < δs)
    (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    (hslack : R γ + Real.log (1 + U * sellQuantile r U / (1 - sellQuantile r U)) ≤ R U - δs)
    (hρ1 : ∀ i ∈ s, virtualCDF (ρ i) 1 = 1 - qo i)
    (hqos : ∀ i ∈ s, qo i ≤ qs i) (hqs1 : ∀ i ∈ s, qs i ≤ 1) (hκ : κ ≤ ∏ i ∈ s, (1 - qs i))
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r (sellQuantile r U))
    (hC1 : ∀ u ∈ Ioo 0 (sellQuantile r U), 1 ≤ rightSlope r u)
    (htop : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope r u ≤ γ)
    (hU1 : 1 < U) (hUγ : U ≤ γ) (hlam : 0 < lam)
    (hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)))
    (hlin : ∀ p ∈ Ioc 0 U, odds r p = p / lam)
    (hu' : 1 < u') (hu'γ' : u' ≤ γ') (hφu1 : 1 ≤ φu) (hφuu' : φu ≤ u')
    (hFu0 : 0 < Fu) (hFu1 : Fu ≤ 1) (hpot_u : pricingPotential (fun _ => Fu) u' ≤ D)
    (hML4_u : ∫ x in φu..γ, (1 - virtualCDF r x) ≤ (u' - φu) * (1 - Fu))
    (hlower : ∀ y ∈ Ico 1 φu,
      ∃ (p φ' Fp Fp' : ℝ),
        vs ≤ p ∧ p ≤ γ' ∧ y ≤ φ' ∧ φ' ≤ γ ∧ 0 < Fp ∧ Fp ≤ 1 ∧
        Fp' = p * Fp / (p * Real.exp (-D) + (p - 1) * Fp * (1 - Real.exp (-D))) ∧
        (γ - y) - (p - y) * (1 - Fp) ≤ ∫ x in y..γ, virtualCDF r x ∧
        (∀ x ∈ Ioo y φ', virtualCDF (diminishCurve r D U) x ≤ Fp') ∧
        ∫ x in φ'..γ, virtualCDF (diminishCurve r D U) x ≤ (γ - φ') - (p - φ') * (1 - Fp') ∧
        R γ + Real.log (1 + p * (1 - Fp) / Fp) ≤ R p - δs) :
    ∫ x in γ'..γ, (Real.exp (-Q x) - Real.exp (-Q γ')) ≤
      ∫ x in (1 : ℝ)..γ, (∏ i ∈ s, virtualCDF (ρ i) x) *
        (virtualCDF r x * Real.exp (-Q γ) -
          virtualCDF (diminishCurve r D U) x * Real.exp (-Q γ')) := by
  obtain ⟨hr', hc', hr0', hq'm, hmax', hrv', hsell, -, -, hFb, -, -, hC1', htop'⟩ :=
    JQTopAtom.diminishTop_data hr hc hr0 hU1 hUγ hlam hD0 hl hlin
  have hr0le : 0 ≤ r 0 := hr0.ge
  have hU0 : 0 < U := by linarith
  -- the old left CDF at `U` is positive: its odds are `U/λ > 0`
  have hF0 : 0 < (valueLaw r).real (Iio U) := by
    have h := hlin U ⟨hU0, le_rfl⟩
    by_contra hneg
    push Not at hneg
    have hz : (valueLaw r).real (Iio U) = 0 := le_antisymm hneg measureReal_nonneg
    simp only [odds, hz, zero_div] at h
    have : 0 < U / lam := div_pos hU0 hlam
    linarith
  have hFeq : (valueLaw r).real (Iio U) = 1 - sellQuantile r U := valueLaw_real_Iio hr hc hr0le U
  have hs1 : sellQuantile r U < 1 := by linarith
  have hq : sellQuantile r U ∈ Ico (0 : ℝ) 1 := ⟨(sellQuantile_mem hc hr0le U).1.1, hs1⟩
  have hrv : r (sellQuantile r U) = U * sellQuantile r U := (mul_sellQuantile_eq hc hr0le hs1).symm
  -- the monopoly-quantile update
  have hq' : 1 - 1 / (1 + JQTopAtom.topOdds (1 - Real.exp (-D)) (Real.exp (-D)) U (odds r U)) =
      diminishCDF D U (1 - sellQuantile r U) := by
    have hFbeq : (valueLaw (diminishCurve r D U)).real (Iio U) =
        1 - 1 / (1 + JQTopAtom.topOdds (1 - Real.exp (-D)) (Real.exp (-D)) U (odds r U)) := by
      unfold diminishCurve
      rw [valueLaw_real_Iio hr' hc' hr0'.ge]
      exact congrArg (1 - ·) hsell
    rw [← hFbeq, ← hFeq, diminishCDF]
    exact hFb
  exact lemma20_E1_curves_full s ρ hvs hvv hvγs hγ' hγ'γ hγ hR hD0 hDs hδ0 hδ1 hκ0 hκ1 hDs_def
    hslack hρ1 hqos hqs1 hκ hr hc hr0 hq hmax hrv hC1 htop hr' hc' hr0' hq'm hmax' hrv' hC1' htop'
    hq' hu' hu'γ' hφu1 hφuu' hFu0 hFu1 hpot_u hML4_u hlower

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
