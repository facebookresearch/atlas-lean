/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.InnerPass
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.TopAtomBridge
public import MathlibExt.GameTheory.MechanismDesign.JQPotentialDiminishMonotone

@[expose] public section

/-! # The inner pass with `v_k ≤ ū`: the top-atom and retirement branches

Algorithm 2 (Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763) can select `ū = v_k` for an active
buyer `k` (e.g. Case II of Lemma 17, `∆ = Ψ(v)`). For such a buyer the selection gives only
`∆_k ≤ Ψ_k(v_k) = ln (1 + λ_k)` (`share_le_pot`; the clamped potential below `ū` is `Ψ_k(v_k)`),
and there are two branches, distinct from the interior case `v_k < ū` (where `∆_k < Ψ_k(v_k)`
always, `share_lt_pot`):

* **top atom**, `0 < ∆_k < Ψ_k(v_k)`: the new buyer is `diminishCurve r ∆ ū`,
  with its whole segment `p/λ̄` up to `ū` and an atom there (`lemma20_E1_topeq`, through
  `lemma20_E1_top` and `JQTopAtom.diminishTop_data`);
* **retirement**, `∆_k = Ψ_k(v_k)` (`e^{-∆} λ = 1 - e^{-∆}`): the new buyer is the zero buyer
  `fun _ => 0` (`lemma20_E1_retire`); the DIMINISH formula would divide by zero.

In both branches the potential drops by `∆_k` on `(0, ū]` (`buyerPot_top_Ioc`,
`buyerPot_retire_Ioc`). `innerCurveEq` chooses the branch, and `innerPass_le` is the inner pass
with `v_k ≤ ū` for every buyer.
-/

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant
open OddsCurve (odds curveOfOdds OddsData)

variable {r : ℝ → ℝ}

/-! ### Potentials on the normalized segment -/

/-- For `r` concave and continuous on `[0, 1]` with `r(0) ≥ 0`, `p > 0`, `lam > 0` and `odds r p
= p / lam`, `0 < sellQuantile r p`. -/
theorem sellQuantile_pos_of_odds (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (hr0 : 0 ≤ r 0) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) (h : odds r p = p / lam) :
    0 < sellQuantile r p := by
  by_contra h0
  push Not at h0
  have hz : sellQuantile r p = 0 := le_antisymm h0 (sellQuantile_mem hc hr0 p).1.1
  have hodds : odds r p = 0 := by
    change (valueLaw r).real (Iio p) / (valueLaw r).real (Ici p) = 0
    rw [valueLaw_real_Ici hr hc hr0, hz, div_zero]
  have := div_pos hp hlam
  linarith

/-- For `r` concave and continuous on `[0, 1]` with `r(0) ≥ 0`, `p > 0`, `lam > 0` and `odds r p
= p / lam`, `sellQuantile r p < 1`. -/
theorem sellQuantile_lt_one_of_odds (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) (hr0 : 0 ≤ r 0) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (h : odds r p = p / lam) : sellQuantile r p < 1 := by
  by_contra h1
  push Not at h1
  have hs1 : sellQuantile r p = 1 := le_antisymm (sellQuantile_mem hc hr0 p).1.2 h1
  have hodds : odds r p = 0 := by
    change (valueLaw r).real (Iio p) / (valueLaw r).real (Ici p) = 0
    rw [valueLaw_real_Iio hr hc hr0, hs1, sub_self, zero_div]
  have := div_pos hp hlam
  linarith

/-- On the normalized segment the potential is `ln (1 + λ)`. -/
theorem buyerPot_eq_log_of_odds (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (hr0 : 0 ≤ r 0) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) (h : odds r p = p / lam) :
    buyerPot r p = Real.log (1 + lam) := by
  rw [buyerPot_eq_log_odds hr hc hr0 (sellQuantile_pos_of_odds hr hc hr0 hp hlam h), h,
    div_div_cancel₀ hp.ne']

/-- The positive denominator is `∆ < ln (1 + λ)`. -/
theorem lt_log_of_hl {lam D : ℝ} (hlam : 0 < lam)
    (hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D))) : D < Real.log (1 + lam) := by
  have h1 : 1 < Real.exp (-D) * (1 + lam) := by linarith
  have h2 := Real.log_lt_log one_pos h1
  rw [Real.log_one, Real.log_mul (Real.exp_pos _).ne' (show (0 : ℝ) < 1 + lam by linarith).ne',
    Real.log_exp] at h2
  linarith

/-- If `lam > 0` and `D < Real.log (1 + lam)`, then `0 < Real.exp (-D) * lam - (1 - Real.exp
(-D))`. -/
theorem hl_of_lt_log {lam D : ℝ} (hlam : 0 < lam) (h : D < Real.log (1 + lam)) :
    0 < Real.exp (-D) * lam - (1 - Real.exp (-D)) := by
  have h1 : Real.exp D < 1 + lam := by
    rw [← Real.exp_log (show (0 : ℝ) < 1 + lam by linarith)]; exact Real.exp_lt_exp.2 h
  have h2 : 1 < Real.exp (-D) * (1 + lam) := by
    rw [Real.exp_neg, ← div_eq_inv_mul, lt_div_iff₀ (Real.exp_pos D), one_mul]; exact h1
  linarith

/-- For `v ≤ ub`, if `D ≤ buyerPotC r v q` for all `q < ub`, then `D ≤ buyerPot r v`. -/
theorem share_le_pot {v ub D : ℝ} (hvub : v ≤ ub)
    (hsel : ∀ q, q < ub → D ≤ buyerPotC r v q) : D ≤ buyerPot r v := by
  have h := hsel (v - 1) (by linarith)
  rwa [buyerPotC, max_eq_right (by linarith : v - 1 ≤ v)] at h

/-- For `r` concave and continuous on `[0, 1]` with `r(0) = 0`, `1 < v < ub`, `lam > 0`,
`(valueLaw r).real (Iio p) < 1` on `(0, ub)`, `odds r p = p / lam` on `(0, v]`, `p / (1 + odds r
p) < v / (1 + v / lam)` for `p ∈ (v, ub)`, and `D ≤ buyerPotC r v q` for all `q < ub` (for any
real `D`; dropping `D > 0` is derived here), we have `D < buyerPot r v`. -/
theorem share_lt_pot {lam v ub D : ℝ}
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hv1 : 1 < v) (hvub : v < ub) (hlam : 0 < lam)
    (hF : ∀ p ∈ Ioo 0 ub, (valueLaw r).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam)
    (hrev : ∀ p ∈ Ioo v ub, p / (1 + odds r p) < v / (1 + v / lam))
    (hsel : ∀ q, q < ub → D ≤ buyerPotC r v q) : D < buyerPot r v := by
  obtain ⟨-, hl, -, -⟩ := share_consequences hr hc hr0 hv1 hvub hlam hF hlin hrev hsel
  rw [buyerPot_eq_log_of_odds hr hc hr0.ge (by linarith) hlam (hlin v ⟨by linarith, le_rfl⟩)]
  exact lt_log_of_hl hlam hl

/-! ### The decrement in the two branches -/

/-- For `p > 0`, `buyerPot (fun _ => 0) p = 0`. -/
theorem buyerPot_zero_curve {p : ℝ} (hp : 0 < p) : buyerPot (fun _ => (0 : ℝ)) p = 0 := by
  have hs : sellQuantile (fun _ => (0 : ℝ)) p = 0 := by
    apply le_antisymm _ (sellQuantile_mem continuousOn_const (le_refl (0 : ℝ)) p).1.1
    refine Real.sSup_le (fun q hq => ?_) le_rfl
    have h : p * q ≤ 0 := hq.2
    nlinarith [hq.1.1]
  rw [buyerPot, hs, sub_zero, pricingPotential_const_one]

/-- **Retirement**: the zero buyer's potential is the old one minus `Ψ(v)` on `(0, v]`. -/
theorem buyerPot_retire_Ioc {lam v D : ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0) (hlam : 0 < lam)
    (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam) (hD : D = buyerPot r v) {p : ℝ}
    (hp : p ∈ Ioc 0 v) : buyerPot (fun _ => (0 : ℝ)) p = buyerPot r p - D := by
  have hv0 : 0 < v := hp.1.trans_le hp.2
  rw [buyerPot_zero_curve hp.1, hD, buyerPot_eq_log_of_odds hr hc hr0.ge hp.1 hlam (hlin p hp),
    buyerPot_eq_log_of_odds hr hc hr0.ge hv0 hlam (hlin v ⟨hv0, le_rfl⟩), sub_self]

/-- The potential of the linear-odds curve with odds `p/μ` up to `U` is `ln (1 + μ)`. -/
theorem buyerPot_linear_curve {U μ p : ℝ} (hU : 0 < U) (hμ : 0 < μ) (hp : p ∈ Ioc 0 U) :
    buyerPot (curveOfOdds U fun x => x / μ) p = Real.log (1 + μ) := by
  have hOD := JQTopAtom.oddsData_linear hU hμ
  have hcont : Continuous (fun x : ℝ => x / μ) := continuous_id.div_const μ
  have hs : sellQuantile (curveOfOdds U fun x => x / μ) p = 1 / (1 + p / μ) := by
    rcases lt_or_eq_of_le hp.2 with h | h
    · exact hOD.sellQuantile_curve ⟨hp.1, h⟩
    · rw [h]
      exact hOD.sellQuantile_curve_top_of_tendsto ((hcont.tendsto U).mono_left nhdsWithin_le_nhds)
  set t := p / μ with ht
  have ht0 : 0 < t := div_pos hp.1 hμ
  have hne : (1 : ℝ) + t ≠ 0 := (show (0 : ℝ) < 1 + t by linarith).ne'
  have h1 : (1 : ℝ) - 1 / (1 + t) = t / (1 + t) := by
    rw [eq_div_iff hne, sub_mul, one_div_mul_cancel hne]; ring
  simp only [buyerPot, pricingPotential, sub_sub_cancel]
  rw [hs, h1, div_div_div_cancel_right₀ hne, ht, one_div_div,
    mul_comm p, div_mul_cancel₀ μ hp.1.ne']

/-- **Top atom**: the potential drops by `∆` on `(0, ū]` when `v = ū` and `∆ < Ψ(ū)`. -/
theorem buyerPot_top_Ioc {lam U D : ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0) (hU : 0 < U) (hlam : 0 < lam)
    (hlin : ∀ p ∈ Ioc 0 U, odds r p = p / lam) (hDlt : D < buyerPot r U) {p : ℝ}
    (hp : p ∈ Ioc 0 U) : buyerPot (diminishCurve r D U) p = buyerPot r p - D := by
  have hpotU := buyerPot_eq_log_of_odds hr hc hr0.ge hU hlam (hlin U ⟨hU, le_rfl⟩)
  have hDlt' : D < Real.log (1 + lam) := by rw [← hpotU]; exact hDlt
  have hl := hl_of_lt_log hlam hDlt'
  have hcurve : diminishCurve r D U =
      curveOfOdds U fun x => x / (Real.exp (-D) * lam - (1 - Real.exp (-D))) := by
    unfold diminishCurve
    exact JQTopAtom.curveOfOdds_congr fun x hx => by
      show JQTopAtom.topOdds (1 - Real.exp (-D)) (Real.exp (-D)) x (odds r x) =
        x / (Real.exp (-D) * lam - (1 - Real.exp (-D)))
      rw [hlin x ⟨hx.1, hx.2.le⟩]
      exact topOdds_linear hx.1 hlam hl
  rw [hcurve, buyerPot_linear_curve hU hl hp,
    buyerPot_eq_log_of_odds hr hc hr0.ge hp.1 hlam (hlin p hp)]
  have h1 : 1 + (Real.exp (-D) * lam - (1 - Real.exp (-D))) = Real.exp (-D) * (1 + lam) := by
    ring
  rw [h1, Real.log_mul (Real.exp_pos _).ne' (show (0 : ℝ) < 1 + lam by linarith).ne',
    Real.log_exp]
  ring

/-! ### (E1) in the two branches -/

/-- Given iteration parameters `1 < vs ≤ v ≤ γs`, `1 < γ' < γ ≤ γs`, `R γ' = R γ + D`, `0 < D ≤
Ds = (vs - 1) / (3 * γs^2) * κ * δs`, `0 < δs ≤ 1 / 2`, `0 < κ ≤ 1`, other buyers `ρ i` with
`virtualCDF (ρ i) 1 = 1 - qo i` and `qo i ≤ qs i ≤ 1` for `i ∈ s` and `κ ≤ ∏ i ∈ s, (1 - qs i)`,
old buyer `r` concave and continuous on `[0, 1]` with `r(0) = 0`, maximized at `sellQuantile r
v`, `1 ≤ rightSlope r u` for `u ∈ (0, sellQuantile r v)`, `rightSlope r ≤ γ` on `(0, 1)`, `1 < v
≤ γ'`, `lam > 0`, `odds r p = p / lam` on `(0, v]`, `D < buyerPot r v`, beyond-top bound
`buyerPotC r v p ≤ D` for `p > v`, and slack `R γ + log (1 + v * sellQuantile r v / (1 -
sellQuantile r v)) ≤ R v - δs`, proves `∫ x in γ'..γ, (exp (-Q x) - exp (-Q γ')) ≤ ∫ x in 1..γ,
(∏ i ∈ s, virtualCDF (ρ i) x) * (virtualCDF r x * exp (-Q γ) - virtualCDF (diminishCurve r D v)
x * exp (-Q γ'))`. -/
theorem lemma20_E1_topeq {ι : Type*} (s : Finset ι) (ρ : ι → ℝ → ℝ) {qo qs : ι → ℝ}
    {κ γs Ds δs vs γ γ' D lam v ub : ℝ}
    (hvs : 1 < vs) (hvv : vs ≤ v) (hvγs : v ≤ γs) (hγ' : 1 < γ') (hγ'γ : γ' < γ)
    (hγ : γ ≤ γs) (hR : R γ' = R γ + D) (hDpos : 0 < D) (hDs : D ≤ Ds) (hδ0 : 0 < δs)
    (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    (hρ1 : ∀ i ∈ s, virtualCDF (ρ i) 1 = 1 - qo i)
    (hqos : ∀ i ∈ s, qo i ≤ qs i) (hqs1 : ∀ i ∈ s, qs i ≤ 1) (hκ : κ ≤ ∏ i ∈ s, (1 - qs i))
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r (sellQuantile r v))
    (hC1 : ∀ u ∈ Ioo 0 (sellQuantile r v), 1 ≤ rightSlope r u)
    (htop : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope r u ≤ γ)
    (hv1 : 1 < v) (hveq : v = ub) (hubγ' : ub ≤ γ') (hlam : 0 < lam)
    (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam) (hDlt : D < buyerPot r v)
    (hshare_beyond : ∀ p, ub < p → buyerPotC r v p ≤ D)
    (hslackAll : ∀ p ∈ Icc v ub, R γ + Real.log (1 + p * (1 - (1 - sellQuantile r p)) /
      (1 - sellQuantile r p)) ≤ R p - δs) :
    ∫ x in γ'..γ, (Real.exp (-Q x) - Real.exp (-Q γ')) ≤
      ∫ x in (1 : ℝ)..γ, (∏ i ∈ s, virtualCDF (ρ i) x) *
        (virtualCDF r x * Real.exp (-Q γ) -
          virtualCDF (diminishCurve r D ub) x * Real.exp (-Q γ')) := by
  subst ub
  have hv0 : 0 < v := by linarith
  have hr0le : 0 ≤ r 0 := hr0.ge
  have hγv : v ≤ γ := hubγ'.trans hγ'γ.le
  have hlv := hlin v ⟨hv0, le_rfl⟩
  have hs0 := sellQuantile_pos_of_odds hr hc hr0le hv0 hlam hlv
  have hs1 := sellQuantile_lt_one_of_odds hr hc hr0le hv0 hlam hlv
  have hrv : r (sellQuantile r v) = v * sellQuantile r v := (mul_sellQuantile_eq hc hr0le hs1).symm
  have hpotv := buyerPot_eq_log_of_odds hr hc hr0le hv0 hlam hlv
  have hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)) :=
    hl_of_lt_log hlam (by rw [← hpotv]; exact hDlt)
  have hbey : ∀ p, v < p → pricingPotential (fun _ => 1 - sellQuantile r p) p ≤ D := fun p hp => by
    have h := hshare_beyond p hp
    rwa [buyerPotC, max_eq_left hp.le] at h
  obtain ⟨φu, Fu, hφ1, hφU, hFu0, hFu1, hpotu, hML4, hY0⟩ :=
    lemma21_top_data_new hr hc hr0 ⟨hs0, hs1⟩ hC1 hv1 le_rfl hDpos.le hbey
  obtain ⟨hr', hc', hr0', -, -, -, -, -, -, hFb, -, -, -, htop'⟩ :=
    JQTopAtom.diminishTop_data hr hc hr0 hv1 hγv hlam hDpos.le hl hlin
  have hr'' : ConcaveOn ℝ (Icc 0 1) (diminishCurve r D v) := hr'
  have hc'' : ContinuousOn (diminishCurve r D v) (Icc 0 1) := hc'
  have hr0'' : diminishCurve r D v 0 = 0 := hr0'
  have htop'' : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope (diminishCurve r D v) u ≤ γ := htop'
  have hFb' : (valueLaw (diminishCurve r D v)).real (Iio v) =
      v * (valueLaw r).real (Iio v) /
        (v * Real.exp (-D) + (v - 1) * (valueLaw r).real (Iio v) * (1 - Real.exp (-D))) := hFb
  rw [valueLaw_real_Iio hr'' hc'' hr0''.ge, valueLaw_real_Iio hr hc hr0le] at hFb'
  have hlink : ∀ p ∈ Icc v v, 1 - p * (1 - sellQuantile r p) / (p * Real.exp (-D) +
      (p - 1) * (1 - sellQuantile r p) * (1 - Real.exp (-D))) ≤
        sellQuantile (diminishCurve r D v) p := by
    intro p hp
    rw [show p = v from le_antisymm hp.2 hp.1]
    linarith [hFb']
  have hlower := lemma21_lower_data_gen (rb := diminishCurve r D v) (γ := γ) (δs := δs)
    (Y0 := φu) (P := v) hr hc hr0 hmax hrv ⟨hs0, hs1⟩ hvv hubγ' hγ'γ hr'' hc'' hr0'' htop''
    hY0 hlink (fun p hp => by
      rw [show p = v from le_antisymm hp.2 hp.1]; exact hslackAll v ⟨le_rfl, le_rfl⟩)
  have hslack := hslackAll v ⟨le_rfl, le_rfl⟩
  rw [sub_sub_cancel] at hslack
  exact lemma20_E1_top s ρ hvs hvv hvγs hγ' hγ'γ hγ hR hDpos.le hDs hδ0 hδ1 hκ0 hκ1 hDs_def
    hslack hρ1 hqos hqs1 hκ hr hc hr0 hmax hC1 htop hv1 hγv hlam hl hlin hv1 hubγ' hφ1 hφU
    hFu0 hFu1 hpotu (hML4 γ hγv) hlower

/-- Given iteration parameters `1 < vs ≤ v ≤ γs`, `1 < γ' < γ ≤ γs`, `R γ' = R γ + D`, `0 < D ≤
Ds = (vs - 1) / (3 * γs^2) * κ * δs`, `0 < δs ≤ 1 / 2`, `0 < κ ≤ 1`, other buyers `ρ i` with
`virtualCDF (ρ i) 1 = 1 - qo i` and `qo i ≤ qs i ≤ 1` for `i ∈ s` and `κ ≤ ∏ i ∈ s, (1 - qs i)`,
old buyer `r` concave and continuous on `[0, 1]` with `r(0) = 0`, maximized at `sellQuantile r
v`, `1 ≤ rightSlope r u` for `u ∈ (0, sellQuantile r v)`, `rightSlope r ≤ γ` on `(0, 1)`, `1 < v
≤ γ'`, `lam > 0`, `odds r p = p / lam` on `(0, v]`, `D = buyerPot r v`, beyond-top bound
`buyerPotC r v p ≤ D` for `p > v`, and slack `R γ + log (1 + v * sellQuantile r v / (1 -
sellQuantile r v)) ≤ R v - δs`, proves `∫ x in γ'..γ, (exp (-Q x) - exp (-Q γ')) ≤ ∫ x in 1..γ,
(∏ i ∈ s, virtualCDF (ρ i) x) * (virtualCDF r x * exp (-Q γ) - virtualCDF (fun _ => 0) x * exp
(-Q γ'))`. -/
theorem lemma20_E1_retire {ι : Type*} (s : Finset ι) (ρ : ι → ℝ → ℝ) {qo qs : ι → ℝ}
    {κ γs Ds δs vs γ γ' D lam v ub : ℝ}
    (hvs : 1 < vs) (hvv : vs ≤ v) (hvγs : v ≤ γs) (hγ' : 1 < γ') (hγ'γ : γ' < γ)
    (hγ : γ ≤ γs) (hR : R γ' = R γ + D) (hDpos : 0 < D) (hDs : D ≤ Ds) (hδ0 : 0 < δs)
    (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    (hρ1 : ∀ i ∈ s, virtualCDF (ρ i) 1 = 1 - qo i)
    (hqos : ∀ i ∈ s, qo i ≤ qs i) (hqs1 : ∀ i ∈ s, qs i ≤ 1) (hκ : κ ≤ ∏ i ∈ s, (1 - qs i))
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r (sellQuantile r v))
    (hC1 : ∀ u ∈ Ioo 0 (sellQuantile r v), 1 ≤ rightSlope r u)
    (htop : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope r u ≤ γ)
    (hv1 : 1 < v) (hveq : v = ub) (hubγ' : ub ≤ γ') (hlam : 0 < lam)
    (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam) (hDeq : D = buyerPot r v)
    (hshare_beyond : ∀ p, ub < p → buyerPotC r v p ≤ D)
    (hslackAll : ∀ p ∈ Icc v ub, R γ + Real.log (1 + p * (1 - (1 - sellQuantile r p)) /
      (1 - sellQuantile r p)) ≤ R p - δs) :
    ∫ x in γ'..γ, (Real.exp (-Q x) - Real.exp (-Q γ')) ≤
      ∫ x in (1 : ℝ)..γ, (∏ i ∈ s, virtualCDF (ρ i) x) *
        (virtualCDF r x * Real.exp (-Q γ) -
          virtualCDF (fun _ => (0 : ℝ)) x * Real.exp (-Q γ')) := by
  subst ub
  have hv0 : 0 < v := by linarith
  have hr0le : 0 ≤ r 0 := hr0.ge
  have hγv : v ≤ γ := hubγ'.trans hγ'γ.le
  have hlv := hlin v ⟨hv0, le_rfl⟩
  have hs0 := sellQuantile_pos_of_odds hr hc hr0le hv0 hlam hlv
  have hs1 := sellQuantile_lt_one_of_odds hr hc hr0le hv0 hlam hlv
  have hrv : r (sellQuantile r v) = v * sellQuantile r v := (mul_sellQuantile_eq hc hr0le hs1).symm
  have hbey : ∀ p, v < p → pricingPotential (fun _ => 1 - sellQuantile r p) p ≤ D := fun p hp => by
    have h := hshare_beyond p hp
    rwa [buyerPotC, max_eq_left hp.le] at h
  obtain ⟨φu, Fu, hφ1, hφU, hFu0, hFu1, hpotu, hML4, hY0⟩ :=
    lemma21_top_data_new hr hc hr0 ⟨hs0, hs1⟩ hC1 hv1 le_rfl hDpos.le hbey
  have hz_conc : ConcaveOn ℝ (Icc 0 1) (fun _ : ℝ => (0 : ℝ)) := concaveOn_const 0 (convex_Icc 0 1)
  have hz_cont : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 1) := continuousOn_const
  have hγ0 : 0 ≤ γ := by linarith
  have hz_top : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope (fun _ : ℝ => (0 : ℝ)) u ≤ γ := fun u _ => by
    have h0 : derivWithin (fun _ : ℝ => (0 : ℝ)) (Ioi u) u = 0 := by simp
    unfold rightSlope; rw [h0]; exact hγ0
  have hF0 : 0 < 1 - sellQuantile r v := by linarith
  have hformula : v * (1 - sellQuantile r v) / (v * Real.exp (-D) +
      (v - 1) * (1 - sellQuantile r v) * (1 - Real.exp (-D))) = 1 := by
    change diminishCDF D v (1 - sellQuantile r v) = 1
    rw [hDeq, buyerPot]
    exact eq_one_of_eq_pricingPotential (F := fun _ => 1 - sellQuantile r v)
      (F' := fun _ => diminishCDF (pricingPotential (fun _ => 1 - sellQuantile r v) v) v
        (1 - sellQuantile r v)) hv0 hF0 (show 1 - sellQuantile r v ≤ 1 by linarith) rfl rfl
  have hlink : ∀ p ∈ Icc v v, 1 - p * (1 - sellQuantile r p) / (p * Real.exp (-D) +
      (p - 1) * (1 - sellQuantile r p) * (1 - Real.exp (-D))) ≤
        sellQuantile (fun _ : ℝ => (0 : ℝ)) p := by
    intro p hp
    rw [show p = v from le_antisymm hp.2 hp.1, hformula, sub_self]
    exact (sellQuantile_mem hz_cont le_rfl v).1.1
  have hlower := lemma21_lower_data_gen (rb := fun _ : ℝ => (0 : ℝ)) (γ := γ) (δs := δs)
    (Y0 := φu) (P := v) hr hc hr0 hmax hrv ⟨hs0, hs1⟩ hvv hubγ' hγ'γ hz_conc hz_cont rfl hz_top
    hY0 hlink (fun p hp => by
      rw [show p = v from le_antisymm hp.2 hp.1]; exact hslackAll v ⟨le_rfl, le_rfl⟩)
  have hslack := hslackAll v ⟨le_rfl, le_rfl⟩
  rw [sub_sub_cancel] at hslack
  have hq' : 1 - 0 = diminishCDF D v (1 - sellQuantile r v) := by
    rw [sub_zero, hDeq, buyerPot]
    exact (eq_one_of_eq_pricingPotential (F := fun _ => 1 - sellQuantile r v)
      (F' := fun _ => diminishCDF (pricingPotential (fun _ => 1 - sellQuantile r v) v) v
        (1 - sellQuantile r v)) hv0 hF0 (show 1 - sellQuantile r v ≤ 1 by linarith) rfl rfl).symm
  exact lemma20_E1_curves_full s ρ hvs hvv hvγs hγ' hγ'γ hγ hR hDpos.le hDs hδ0 hδ1 hκ0 hκ1
    hDs_def hslack hρ1 hqos hqs1 hκ hr hc hr0 ⟨hs0.le, hs1⟩ hmax hrv hC1 htop hz_conc hz_cont rfl
    ⟨le_rfl, zero_le_one⟩ (fun _ _ => le_rfl) (by simp)
    (fun u hu => absurd hu.2 (not_lt.2 hu.1.le)) hz_top hq' hv1 hubγ' hφ1 hφU hFu0 hFu1 hpotu
    (hML4 γ hγv) hlower

/-! ### The inner pass with `v_k ≤ ū` -/

/-- `innerCurveEq rr vv d ub i` is `rr i` if `d i ≤ 0`, `fun _ => 0` if `0 < d i` and `buyerPot
(rr i) (vv i) ≤ d i`, and `diminishCurve (rr i) (d i) ub` otherwise. -/
noncomputable def innerCurveEq (rr : ℕ → ℝ → ℝ) (vv d : ℕ → ℝ) (ub : ℝ) (i : ℕ) : ℝ → ℝ :=
  if d i ≤ 0 then rr i
  else if buyerPot (rr i) (vv i) ≤ d i then fun _ => 0 else diminishCurve (rr i) (d i) ub

/-- `hybridCurveEq rr vv d ub k i` is `innerCurveEq rr vv d ub i` if `i < k`, and `rr i`
otherwise. -/
noncomputable def hybridCurveEq (rr : ℕ → ℝ → ℝ) (vv d : ℕ → ℝ) (ub : ℝ) (k i : ℕ) : ℝ → ℝ :=
  if i < k then innerCurveEq rr vv d ub i else rr i

/-- When `d i ≤ 0`, `innerCurveEq rr vv d ub i = rr i`. -/
theorem innerCurveEq_of_nonpos {rr : ℕ → ℝ → ℝ} {vv d : ℕ → ℝ} {ub : ℝ} {i : ℕ}
    (h : d i ≤ 0) : innerCurveEq rr vv d ub i = rr i := by
  simp only [innerCurveEq, h, ↓reduceIte]

/-- When `0 < d i < buyerPot (rr i) (vv i)`, `innerCurveEq` applies `diminishCurve` with share
`d i`. -/
theorem innerCurveEq_of_lt {rr : ℕ → ℝ → ℝ} {vv d : ℕ → ℝ} {ub : ℝ} {i : ℕ}
    (h0 : 0 < d i) (hlt : d i < buyerPot (rr i) (vv i)) :
    innerCurveEq rr vv d ub i = diminishCurve (rr i) (d i) ub := by
  simp only [innerCurveEq, not_le.mpr h0, not_le.mpr hlt, ↓reduceIte]

/-- When `0 < d i` and `buyerPot (rr i) (vv i) ≤ d i`, `innerCurveEq rr vv d ub i = fun _ => 0`. -/
theorem innerCurveEq_of_ge {rr : ℕ → ℝ → ℝ} {vv d : ℕ → ℝ} {ub : ℝ} {i : ℕ}
    (h0 : 0 < d i) (hge : buyerPot (rr i) (vv i) ≤ d i) :
    innerCurveEq rr vv d ub i = fun _ => 0 := by
  simp only [innerCurveEq, not_le.mpr h0, hge, ↓reduceIte]

/- **(E1) for every process of the inner pass**, with shares that may vanish and `v_k ≤ ū`
(interior, top-atom and retirement branches). Selling and strict revenue decay below
`ub` are required only for buyers with positive share. -/
theorem innerPass_le_positive_support {n : ℕ} {rr : ℕ → ℝ → ℝ} {d vv lam qold qnew qs γ : ℕ → ℝ}
    {κ γs Ds δs vs ub : ℝ}
    (hvs : 1 < vs) (hδ0 : 0 < δs) (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    -- the outer data
    (hγpos : ∀ k ≤ n, 1 < γ k) (hγ0 : γ 0 ≤ γs)
    (hRstep : ∀ k < n, R (γ (k + 1)) = R (γ k) + d k)
    (hd0 : ∀ k < n, 0 ≤ d k) (hdDs : ∀ k < n, d k ≤ Ds)
    (hsel : ∀ k < n, 0 < d k → ∀ q, q < ub → d k ≤ buyerPotC (rr k) (vv k) q)
    (hbey : ∀ k < n, 0 < d k → ∀ p, ub < p → buyerPotC (rr k) (vv k) p ≤ d k)
    (h33 : ∀ p ∈ Ioc 1 ub, R (γ 0) + ∑ i ∈ Finset.range n, buyerPot (rr i) p ≤ R p - δs)
    -- each buyer at the start of the iteration
    (hr : ∀ k < n, ConcaveOn ℝ (Icc 0 1) (rr k)) (hc : ∀ k < n, ContinuousOn (rr k) (Icc 0 1))
    (hr0 : ∀ k < n, rr k 0 = 0)
    (hmax : ∀ k < n, ∀ x ∈ Icc (0 : ℝ) 1, rr k x ≤ rr k (sellQuantile (rr k) (vv k)))
    (hC1 : ∀ k < n, ∀ u ∈ Ioo 0 (sellQuantile (rr k) (vv k)), 1 ≤ rightSlope (rr k) u)
    (htop : ∀ k < n, ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope (rr k) u ≤ γ k)
    (hv1 : ∀ k < n, 1 < vv k) (hvvs : ∀ k < n, vs ≤ vv k) (hvγs : ∀ k < n, vv k ≤ γs)
    (hvub : ∀ k < n, vv k ≤ ub) (hlam : ∀ k < n, 0 < lam k)
    (hF : ∀ k < n, 0 < d k → ∀ p ∈ Ioo 0 ub, (valueLaw (rr k)).real (Iio p) < 1)
    (hlin : ∀ k < n, ∀ p ∈ Ioc 0 (vv k), odds (rr k) p = p / lam k)
    (hrev : ∀ k < n, 0 < d k → ∀ p ∈ Ioo (vv k) ub,
      p / (1 + odds (rr k) p) < vv k / (1 + vv k / lam k))
    -- the other buyers' quantile data, inequalities (6)–(7)
    (hold1 : ∀ i < n, virtualCDF (rr i) 1 = 1 - qold i)
    (hnew1 : ∀ i < n, virtualCDF (innerCurveEq rr vv d ub i) 1 = 1 - qnew i)
    (hqold : ∀ i < n, qold i ≤ qs i) (hqnew : ∀ i < n, qnew i ≤ qs i)
    (hqs0 : ∀ i < n, 0 ≤ qs i) (hqs1 : ∀ i < n, qs i ≤ 1)
    (hκ : κ ≤ ∏ i ∈ Finset.range n, (1 - qs i)) :
    ∀ k < n,
      ∫ x in γ (k + 1)..γ k, (Real.exp (-Q x) - Real.exp (-Q (γ (k + 1)))) ≤
        ∫ x in (1 : ℝ)..γ k, (∏ i ∈ (Finset.range n).erase k,
            virtualCDF (hybridCurveEq rr vv d ub k i) x) *
          (virtualCDF (rr k) x * Real.exp (-Q (γ k)) -
            virtualCDF (innerCurveEq rr vv d ub k) x * Real.exp (-Q (γ (k + 1)))) := by
  intro k hk
  -- `R(γ_j) = R(γ_0) + ∑_{i<j} ∆_i` and `γ_j ≤ γ_0`
  have hRsum : ∀ j ≤ n, R (γ j) = R (γ 0) + ∑ i ∈ Finset.range j, d i := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [hRstep j (by omega), ih (by omega), Finset.sum_range_succ]
      ring
  have hγle : ∀ j ≤ n, γ j ≤ γ 0 := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih =>
      intro hj
      exact (gamma_le (hγpos j (by omega)) (hγpos (j + 1) hj) (hRstep j (by omega))
        (hd0 j (by omega))).trans (ih (by omega))
  have hγk : γ k ≤ γs := (hγle k hk.le).trans hγ0
  have hk1 : 1 < γ k := hγpos k hk.le
  have hk1' : 1 < γ (k + 1) := hγpos (k + 1) hk
  set v := vv k with hv
  have hv0 : 0 < v := by linarith [hv1 k hk]
  have hub1 : 1 < ub := (hv1 k hk).trans_le (hvub k hk)
  -- `∆* ≤ δ*`
  have hDsδ : Ds ≤ δs := by
    have hγs1 : 1 < γs := (hv1 k hk).trans_le (hvγs k hk)
    have hvsγ : vs ≤ γs := (hvvs k hk).trans (hvγs k hk)
    have hsq : γs ≤ γs ^ 2 := by nlinarith
    have hfrac : (vs - 1) / (3 * γs ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hfrac0 : 0 ≤ (vs - 1) / (3 * γs ^ 2) := div_nonneg (by linarith) (by positivity)
    have h1 : (vs - 1) / (3 * γs ^ 2) * κ ≤ 1 :=
      (mul_le_mul hfrac hκ1 hκ0.le zero_le_one).trans (by norm_num)
    rw [hDs_def]
    exact mul_le_of_le_one_left hδ0.le h1
  -- the processed and the remaining buyers
  set A := (Finset.range n).filter (· < k) with hA
  set B := (Finset.range n).filter (fun i => ¬ i < k) with hB
  have hkB : k ∈ B := Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, lt_irrefl k⟩
  have hAB : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
  have hAr : A = Finset.range k := by
    ext i; simp only [hA, Finset.mem_filter, Finset.mem_range]; omega
  have hUr : A ∪ B = Finset.range n :=
    Finset.filter_union_filter_not_eq (fun i => i < k) (Finset.range n)
  -- the decrements of the processed buyers on `[v, ū]`
  have hdim : ∀ i ∈ A, ∀ p ∈ Icc v ub,
      buyerPot (innerCurveEq rr vv d ub i) p = buyerPot (rr i) p - d i := by
    intro i hi p hp
    have hin : i < n := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    have hp0 : 0 < p := hv0.trans_le hp.1
    by_cases hdi : 0 < d i
    · rcases lt_or_eq_of_le (hvub i hin) with hlt | heq
      · rw [innerCurveEq_of_lt hdi (share_lt_pot (hr i hin) (hc i hin) (hr0 i hin) (hv1 i hin)
          hlt (hlam i hin) (hF i hin hdi) (hlin i hin) (hrev i hin hdi) (hsel i hin hdi))]
        exact buyerPot_share_Ioc (hr i hin) (hc i hin) (hr0 i hin) (hv1 i hin) hlt
          (hlam i hin) (hF i hin hdi) (hlin i hin) (hrev i hin hdi) hdi (hsel i hin hdi) ⟨hp0, hp.2⟩
      · have hlin' : ∀ x ∈ Ioc 0 ub, odds (rr i) x = x / lam i := by
          rw [← heq]; exact hlin i hin
        by_cases hge : buyerPot (rr i) (vv i) ≤ d i
        · rw [innerCurveEq_of_ge hdi hge]
          exact buyerPot_retire_Ioc (hr i hin) (hc i hin) (hr0 i hin) (hlam i hin) (hlin i hin)
            (le_antisymm (share_le_pot (hvub i hin) (hsel i hin hdi)) hge)
            ⟨hp0, by rw [heq]; exact hp.2⟩
        · rw [innerCurveEq_of_lt hdi (not_le.1 hge)]
          exact buyerPot_top_Ioc (hr i hin) (hc i hin) (hr0 i hin) (hp0.trans_le hp.2)
            (hlam i hin) hlin' (by rw [← heq]; exact not_le.1 hge) ⟨hp0, hp.2⟩
    · have hle : d i ≤ 0 := not_lt.1 hdi
      rw [innerCurveEq_of_nonpos hle, le_antisymm hle (hd0 i hin), sub_zero]
  -- buyer `k`'s slack on `[v, ū]`
  have hslackAll := slackAll_process (rr := rr) (rb := innerCurveEq rr vv d ub) hkB hAB hdim
    (fun i _ p hp => buyerPot_nonneg_all _ (hv0.trans_le hp.1).le)
    (fun i _ p hp => buyerPot_nonneg_all _ (hv0.trans_le hp.1).le)
    (Rγk := R (γ k)) (Rγ := R (γ 0)) (by rw [hAr]; exact hRsum k hk.le)
    (fun p hp => by
      rw [hUr]
      exact h33 p ⟨(hv1 k hk).trans_le hp.1, hp.2⟩)
  rcases eq_or_lt_of_le (hd0 k hk) with hdk | hdk
  · -- zero share
    have hγeq : γ (k + 1) = γ k :=
      gamma_eq_of_zero hk1 hk1' (by rw [hRstep k hk, ← hdk])
    have hcurve : innerCurveEq rr vv d ub k = rr k := by
      have hle : d k ≤ 0 := by rw [← hdk]
      exact innerCurveEq_of_nonpos hle
    rw [hγeq, hcurve]
    exact lemma20_E1_zero _ _ _ _
  · -- positive share
    have hγlt : γ (k + 1) < γ k := gamma_lt_of_pos hk1 hk1' (hRstep k hk) hdk
    have hubγ' : ub ≤ γ (k + 1) := by
      have hsl := hslackAll ub ⟨hvub k hk, le_rfl⟩
      rw [← buyerPot_eq'] at hsl
      exact le_gamma hub1 hk1' (hRstep k hk) hsl (buyerPot_nonneg_all _ (by linarith))
        ((hdDs k hk).trans hDsδ)
    -- the other buyers
    have hκ' : κ ≤ ∏ i ∈ (Finset.range n).erase k, (1 - qs i) := by
      have hmem : k ∈ Finset.range n := Finset.mem_range.2 hk
      rw [← Finset.mul_prod_erase (Finset.range n) (fun i => 1 - qs i) hmem] at hκ
      have hP : 0 ≤ ∏ i ∈ (Finset.range n).erase k, (1 - qs i) :=
        Finset.prod_nonneg fun i hi => by
          linarith [hqs1 i (Finset.mem_range.1 (Finset.mem_of_mem_erase hi))]
      have h1 : 1 - qs k ≤ 1 := by linarith [hqs0 k hk]
      have h2 := mul_le_mul_of_nonneg_right h1 hP
      rw [one_mul] at h2
      exact hκ.trans h2
    have hρ1 : ∀ i ∈ (Finset.range n).erase k, virtualCDF (hybridCurveEq rr vv d ub k i) 1 =
        1 - (if i < k then qnew i else qold i) := by
      intro i hi
      have hin := Finset.mem_range.1 (Finset.mem_of_mem_erase hi)
      unfold hybridCurveEq
      split_ifs
      · exact hnew1 i hin
      · exact hold1 i hin
    have hqos : ∀ i ∈ (Finset.range n).erase k,
        (if i < k then qnew i else qold i) ≤ qs i := by
      intro i hi
      have hin := Finset.mem_range.1 (Finset.mem_of_mem_erase hi)
      split_ifs
      · exact hqnew i hin
      · exact hqold i hin
    have hqs1' : ∀ i ∈ (Finset.range n).erase k, qs i ≤ 1 := fun i hi =>
      hqs1 i (Finset.mem_range.1 (Finset.mem_of_mem_erase hi))
    rcases lt_or_eq_of_le (hvub k hk) with hlt | heq
    · -- interior: `v_k < ū`
      rw [innerCurveEq_of_lt hdk (share_lt_pot (hr k hk) (hc k hk) (hr0 k hk) (hv1 k hk) hlt
        (hlam k hk) (hF k hk hdk) (hlin k hk) (hrev k hk hdk) (hsel k hk hdk))]
      exact lemma20_E1_share ((Finset.range n).erase k) (hybridCurveEq rr vv d ub k)
        (qo := fun i => if i < k then qnew i else qold i) (qs := qs)
        hvs (hvvs k hk) (hvγs k hk) hk1' hγlt hγk (hRstep k hk) hdk (hdDs k hk) hδ0 hδ1 hκ0 hκ1
        hDs_def hρ1 hqos hqs1' hκ' (hr k hk) (hc k hk) (hr0 k hk) (hmax k hk) (hC1 k hk)
        (htop k hk) (hv1 k hk) hlt hubγ' (hlam k hk) (hF k hk hdk) (hlin k hk) (hrev k hk hdk)
        (hsel k hk hdk) (hbey k hk hdk) hslackAll
    · by_cases hge : buyerPot (rr k) (vv k) ≤ d k
      · -- retirement: `v_k = ū`, `∆_k = Ψ_k(v_k)`
        rw [innerCurveEq_of_ge hdk hge]
        exact lemma20_E1_retire ((Finset.range n).erase k) (hybridCurveEq rr vv d ub k)
          (qo := fun i => if i < k then qnew i else qold i) (qs := qs)
          hvs (hvvs k hk) (hvγs k hk) hk1' hγlt hγk (hRstep k hk) hdk (hdDs k hk) hδ0 hδ1 hκ0
          hκ1 hDs_def hρ1 hqos hqs1' hκ' (hr k hk) (hc k hk) (hr0 k hk) (hmax k hk) (hC1 k hk)
          (htop k hk) (hv1 k hk) heq hubγ' (hlam k hk) (hlin k hk)
          (le_antisymm (share_le_pot (hvub k hk) (hsel k hk hdk)) hge) (hbey k hk hdk) hslackAll
      · -- top atom: `v_k = ū`, `0 < ∆_k < Ψ_k(v_k)`
        rw [innerCurveEq_of_lt hdk (not_le.1 hge)]
        exact lemma20_E1_topeq ((Finset.range n).erase k) (hybridCurveEq rr vv d ub k)
          (qo := fun i => if i < k then qnew i else qold i) (qs := qs)
          hvs (hvvs k hk) (hvγs k hk) hk1' hγlt hγk (hRstep k hk) hdk (hdDs k hk) hδ0 hδ1 hκ0
          hκ1 hDs_def hρ1 hqos hqs1' hκ' (hr k hk) (hc k hk) (hr0 k hk) (hmax k hk) (hC1 k hk)
          (htop k hk) (hv1 k hk) heq hubγ' (hlam k hk) (hlin k hk) (not_le.1 hge)
          (hbey k hk hdk) hslackAll

/-- Let `1 < vs`, `0 < δs ≤ 1/2`, `0 < κ ≤ 1` and `Ds = (vs - 1) / (3 * γs^2) * κ * δs`. Let `1
< γ k` for `k ≤ n` and `γ 0 ≤ γs`. For `k < n` let `R (γ (k + 1)) = R (γ k) + d k` and `0 ≤ d k
≤ Ds`, and, when `0 < d k`, `d k ≤ buyerPotC (rr k) (vv k) q` for `q < ub` and `buyerPotC (rr k)
(vv k) p ≤ d k` for `p > ub`. Let `R (γ 0) + ∑ i ∈ Finset.range n, buyerPot (rr i) p ≤ R p - δs`
for `p ∈ (1, ub]`. For `k < n` let `rr k` be concave and continuous on `[0, 1]` with `rr k 0 =
0` and maximized at `sellQuantile (rr k) (vv k)`, with `1 ≤ rightSlope (rr k) u` on `(0,
sellQuantile (rr k) (vv k))` and `rightSlope (rr k) u ≤ γ k` on `(0, 1)`. Let `1 < vv k`, `vs ≤
vv k ≤ γs`, `vv k ≤ ub` and `0 < lam k`, with `(valueLaw (rr k)).real (Iio p) < 1` on `(0, ub)`,
`odds (rr k) p = p / lam k` on `(0, vv k]`, and `p / (1 + odds (rr k) p) < vv k / (1 + vv k /
lam k)` on `(vv k, ub)`. For `i < n` let `virtualCDF (rr i) 1 = 1 - qold i` and `virtualCDF
(innerCurveEq rr vv d ub i) 1 = 1 - qnew i`, with `qold i ≤ qs i`, `qnew i ≤ qs i` and `0 ≤ qs i
≤ 1`, and let `κ ≤ ∏ i ∈ Finset.range n, (1 - qs i)`. Then for every `k < n`, `∫ x in γ (k +
1)..γ k, (exp (-Q x) - exp (-Q (γ (k + 1)))) ≤ ∫ x in 1..γ k, (∏ i ∈ (Finset.range n).erase k,
virtualCDF (hybridCurveEq rr vv d ub k i) x) * (virtualCDF (rr k) x * exp (-Q (γ k)) -
virtualCDF (innerCurveEq rr vv d ub k) x * exp (-Q (γ (k + 1))))`. -/
theorem innerPass_le {n : ℕ} {rr : ℕ → ℝ → ℝ} {d vv lam qold qnew qs γ : ℕ → ℝ}
    {κ γs Ds δs vs ub : ℝ}
    (hvs : 1 < vs) (hδ0 : 0 < δs) (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    -- the outer data
    (hγpos : ∀ k ≤ n, 1 < γ k) (hγ0 : γ 0 ≤ γs)
    (hRstep : ∀ k < n, R (γ (k + 1)) = R (γ k) + d k)
    (hd0 : ∀ k < n, 0 ≤ d k) (hdDs : ∀ k < n, d k ≤ Ds)
    (hsel : ∀ k < n, 0 < d k → ∀ q, q < ub → d k ≤ buyerPotC (rr k) (vv k) q)
    (hbey : ∀ k < n, 0 < d k → ∀ p, ub < p → buyerPotC (rr k) (vv k) p ≤ d k)
    (h33 : ∀ p ∈ Ioc 1 ub, R (γ 0) + ∑ i ∈ Finset.range n, buyerPot (rr i) p ≤ R p - δs)
    -- each buyer at the start of the iteration
    (hr : ∀ k < n, ConcaveOn ℝ (Icc 0 1) (rr k)) (hc : ∀ k < n, ContinuousOn (rr k) (Icc 0 1))
    (hr0 : ∀ k < n, rr k 0 = 0)
    (hmax : ∀ k < n, ∀ x ∈ Icc (0 : ℝ) 1, rr k x ≤ rr k (sellQuantile (rr k) (vv k)))
    (hC1 : ∀ k < n, ∀ u ∈ Ioo 0 (sellQuantile (rr k) (vv k)), 1 ≤ rightSlope (rr k) u)
    (htop : ∀ k < n, ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope (rr k) u ≤ γ k)
    (hv1 : ∀ k < n, 1 < vv k) (hvvs : ∀ k < n, vs ≤ vv k) (hvγs : ∀ k < n, vv k ≤ γs)
    (hvub : ∀ k < n, vv k ≤ ub) (hlam : ∀ k < n, 0 < lam k)
    (hF : ∀ k < n, ∀ p ∈ Ioo 0 ub, (valueLaw (rr k)).real (Iio p) < 1)
    (hlin : ∀ k < n, ∀ p ∈ Ioc 0 (vv k), odds (rr k) p = p / lam k)
    (hrev : ∀ k < n, ∀ p ∈ Ioo (vv k) ub,
      p / (1 + odds (rr k) p) < vv k / (1 + vv k / lam k))
    -- the other buyers' quantile data, inequalities (6)–(7)
    (hold1 : ∀ i < n, virtualCDF (rr i) 1 = 1 - qold i)
    (hnew1 : ∀ i < n, virtualCDF (innerCurveEq rr vv d ub i) 1 = 1 - qnew i)
    (hqold : ∀ i < n, qold i ≤ qs i) (hqnew : ∀ i < n, qnew i ≤ qs i)
    (hqs0 : ∀ i < n, 0 ≤ qs i) (hqs1 : ∀ i < n, qs i ≤ 1)
    (hκ : κ ≤ ∏ i ∈ Finset.range n, (1 - qs i)) :
    ∀ k < n,
      ∫ x in γ (k + 1)..γ k, (Real.exp (-Q x) - Real.exp (-Q (γ (k + 1)))) ≤
        ∫ x in (1 : ℝ)..γ k, (∏ i ∈ (Finset.range n).erase k,
            virtualCDF (hybridCurveEq rr vv d ub k i) x) *
          (virtualCDF (rr k) x * Real.exp (-Q (γ k)) -
            virtualCDF (innerCurveEq rr vv d ub k) x * Real.exp (-Q (γ (k + 1)))) := by
  exact innerPass_le_positive_support hvs hδ0 hδ1 hκ0 hκ1 hDs_def hγpos hγ0 hRstep hd0 hdDs hsel
    hbey h33 hr hc hr0 hmax hC1 htop hv1 hvvs hvγs hvub hlam (fun k hk _ => hF k hk) hlin
    (fun k hk _ => hrev k hk) hold1 hnew1 hqold hqnew hqs0 hqs1 hκ

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
