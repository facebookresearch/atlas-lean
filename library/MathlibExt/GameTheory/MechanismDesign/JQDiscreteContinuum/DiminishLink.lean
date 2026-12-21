/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Lemma21Lower

/-! # The DIMINISH link `1 - Fp' ≤ s̄(p)` and (E1) with Lemma 21.2 discharged

* `oddsData_diminish`: the DIMINISHed odds `Ȳ` satisfy `OddsCurve.OddsData` on `(0, ū)`.
* `sellQuantile_diminishCurve`: inside the new support, `s̄(p) = 1 - Fp'` exactly, where `Fp'` is
  the DIMINISH closed form at the old left CDF `1 - s(p)`, for `p ∈ [v, ū)`.
* `hlink_diminishCurve`: `1 - Fp' ≤ s̄(p)` on `[v, Uₒ]`, given that the potential at every
  `p ∈ [ū, Uₒ]` is at most `∆` (there `Fp' ≥ 1`, `one_sub_formula_nonpos`).
* `lemma20_E1_step_lower`: (E1) for the actual algorithm-selected step with Lemma 21's lower data
  discharged by `lemma21_lower_data`. Remaining premises: the iteration data, `Uₒ ≤ γ̄`, the
  (C2) slack at every `p ∈ [v, Uₒ]`, and the potential bound `Ψ(p) ≤ ∆` on `[ū, Uₒ]`.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant
open OddsCurve (odds curveOfOdds OddsData)

/-- **`OddsData` for the DIMINISH-transformed odds.** Given `r` concave and continuous on `[0,
1]` with `r(0) = 0`, `0 < v < U`, `lam > 0`, `D ≥ 0`, `exp (-D) * lam - (1 - exp (-D)) > 0`,
`(valueLaw r).real (Iio p) < 1` on `(0, U)`, linear segment `odds r p = p / lam` on `(0, v]`,
and positive denominator `exp (-D) * p - (1 - exp (-D)) * odds r p > 0` on `(0, U)`, the
transformed function `p ↦ topOdds (1 - exp (-D)) (exp (-D)) p (odds r p)` satisfies `OddsData
U`. -/
theorem oddsData_diminish {r : ℝ → ℝ} {lam v U D : ℝ}
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hv0 : 0 < v) (hvU : v < U) (hlam : 0 < lam)
    (hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)))
    (hF : ∀ p ∈ Ioo 0 U, (valueLaw r).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam)
    (hpot : ∀ p ∈ Ioo 0 U, 0 < Real.exp (-D) * p - (1 - Real.exp (-D)) * odds r p)
    (hD0 : 0 ≤ D) :
    OddsData U fun p => JQTopAtom.topOdds (1 - Real.exp (-D)) (Real.exp (-D)) p (odds r p) := by
  set d := Real.exp (-D)
  set c := 1 - d
  set Yb := fun p => JQTopAtom.topOdds c d p (odds r p) with hYb
  have hd0 : 0 < d := Real.exp_pos _
  have hd1 : d ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hc0 : 0 ≤ c := by simp only [c]; linarith
  have hr0le : 0 ≤ r 0 := hr0.ge
  obtain ⟨hYconv, -, -⟩ := OddsCurve.odds_convexOn_Ioo hr hc hr0le hF
  have hYnn : ∀ p, 0 ≤ odds r p := OddsCurve.odds_nonneg hr hc hr0le
  set lamb := d * lam - c
  have hYb_lin : ∀ p ∈ Ioc 0 v, Yb p = p / lamb := fun p hp => by
    simp only [Yb]; rw [hlin p hp]; exact topOdds_linear hp.1 hlam hl
  have hYb_nn : ∀ p ∈ Ioo 0 U, 0 ≤ Yb p := fun p hp => by
    simp only [Yb, JQTopAtom.topOdds]
    exact div_nonneg (mul_nonneg hp.1.le (hYnn p)) (hpot p hp).le
  have hYb_conv : ConvexOn ℝ (Ioo 0 U) Yb :=
    convexOn_topOdds hc0 hd0.le isOpen_Ioo (fun p hp => hp.1) hYconv hpot
  have hYb_lim : Tendsto Yb (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun p : ℝ => p / lamb) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun p : ℝ => p / lamb) (𝓝 0) (𝓝 (0 / lamb)) :=
        (continuous_id.div_const _).tendsto 0
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hv0] with p hp using (hYb_lin p hp).symm
  exact ⟨by linarith, hYb_nn, monotoneOn_of_convexOn_tendsto_zero hYb_conv hYb_nn hYb_lim,
    hYb_conv, hYb_lim⟩

/-- **Closed-form selling quantile of `diminishCurve` on `[v, U)`.** Under the hypotheses of
`oddsData_diminish` together with `sellQuantile r v < 1`, for every `p ∈ [v, U)`, `sellQuantile
(diminishCurve r D U) p = 1 - Fp'`, where `Fp' = p * F / (p * exp (-D) + (p - 1) * F * (1 - exp
(-D)))` at `F = 1 - sellQuantile r p`. -/
theorem sellQuantile_diminishCurve {r : ℝ → ℝ} {lam v U D : ℝ}
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hv0 : 0 < v) (hvU : v < U) (hlam : 0 < lam)
    (hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)))
    (hF : ∀ p ∈ Ioo 0 U, (valueLaw r).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam)
    (hpot : ∀ p ∈ Ioo 0 U, 0 < Real.exp (-D) * p - (1 - Real.exp (-D)) * odds r p)
    (hD0 : 0 ≤ D) (hsv1 : sellQuantile r v < 1) {p : ℝ} (hp : p ∈ Ico v U) :
    sellQuantile (diminishCurve r D U) p = 1 - p * (1 - sellQuantile r p) /
      (p * Real.exp (-D) + (p - 1) * (1 - sellQuantile r p) * (1 - Real.exp (-D))) := by
  have hOD := oddsData_diminish hr hc hr0 hv0 hvU hlam hl hF hlin hpot hD0
  have hp0 : 0 < p := hv0.trans_le hp.1
  have hr0le : 0 ≤ r 0 := hr0.ge
  have hs := hOD.sellQuantile_curve ⟨hp0, hp.2⟩
  unfold diminishCurve
  rw [hs]
  obtain ⟨-, -, hYeq⟩ := OddsCurve.odds_convexOn_Ioo hr hc hr0le hF
  have hFeq : (valueLaw r).real (Iio p) = 1 - sellQuantile r p := valueLaw_real_Iio hr hc hr0le p
  have hsp1 : sellQuantile r p < 1 := (sellQuantile_antitone (r := r) hr0le hp.1).trans_lt hsv1
  have hsp0 : 0 < sellQuantile r p := by have := hF p ⟨hp0, hp.2⟩; linarith
  set F := 1 - sellQuantile r p with hFdef
  have hF0 : 0 < F := by linarith
  have hF1 : F < 1 := by linarith
  have hYp : odds r p = F / (1 - F) := by rw [hYeq p ⟨hp0, hp.2⟩, hFeq]
  have hden : 0 < Real.exp (-D) * p - (1 - Real.exp (-D)) * (F / (1 - F)) := by
    rw [← hYp]; exact hpot p ⟨hp0, hp.2⟩
  have hodds := odds_diminishCDF hp0 hF0 hF1 hden
  rw [← hYp] at hodds
  set Yb := JQTopAtom.topOdds (1 - Real.exp (-D)) (Real.exp (-D)) p (odds r p)
  have hYb0 : 0 ≤ Yb := hOD.nonneg p ⟨hp0, hp.2⟩
  -- `F̄ < 1`, so `1 - F̄ = 1/(1 + Ȳ)`
  have hlt : diminishCDF D p F < 1 := by
    by_contra hge
    push Not at hge
    have hle : diminishCDF D p F ≤ 1 := (mem_Icc_of_le_pricingPotential (F := fun _ => F)
      (F' := fun _ => diminishCDF D p F) hp0 hF0 hF1.le hD0 ?_ rfl).2
    · have heq : diminishCDF D p F = 1 := le_antisymm hle hge
      rw [heq, sub_self, div_zero] at hodds
      have hYpos : 0 < odds r p := by rw [hYp]; exact div_pos hF0 (by linarith)
      have : 0 < Yb := div_pos (mul_pos hp0 hYpos) (hpot p ⟨hp0, hp.2⟩)
      linarith
    · have hexp : Real.exp (pricingPotential (fun _ => F) p) = 1 + p * ((1 - F) / F) :=
        Real.exp_log (by have := mul_nonneg hp0.le (div_nonneg (by linarith : 0 ≤ 1 - F) hF0.le)
                         linarith)
      rw [← Real.exp_le_exp, hexp]
      have hFF : 0 < F / (1 - F) := div_pos hF0 (by linarith)
      have h1 : 1 ≤ Real.exp (-D) * (1 + p * ((1 - F) / F)) := by
        rw [← sub_nonneg]
        have : Real.exp (-D) * (1 + p * ((1 - F) / F)) - 1 =
            (Real.exp (-D) * p - (1 - Real.exp (-D)) * (F / (1 - F))) / (F / (1 - F)) := by
          field_simp; ring
        rw [this]; positivity
      have : Real.exp D = 1 / Real.exp (-D) := by rw [Real.exp_neg, one_div, inv_inv]
      rw [this, div_le_iff₀ (Real.exp_pos _)]
      linarith
  have h1F : 0 < 1 - diminishCDF D p F := by linarith
  rw [div_eq_iff h1F.ne'] at hodds
  rw [← diminishCDF]
  have : 1 + Yb ≠ 0 := by linarith
  rw [div_eq_iff this]
  linarith

/-- **Selling-quantile lower bound on `[v, Uo]`.** Under the hypotheses of
`sellQuantile_diminishCurve` with `1 < v < U`, together with the beyond-cutoff potential bound
`pricingPotential (fun _ => 1 - sellQuantile r p) p ≤ D` on `[U, Uo]`, every `p ∈ [v, Uo]`
satisfies `1 - Fp' ≤ sellQuantile (diminishCurve r D U) p`, where `Fp'` is the closed-form
DIMINISH update at `1 - sellQuantile r p`. -/
theorem hlink_diminishCurve {r : ℝ → ℝ} {lam v U Uo D : ℝ}
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hv1 : 1 < v) (hvU : v < U) (hlam : 0 < lam)
    (hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)))
    (hF : ∀ p ∈ Ioo 0 U, (valueLaw r).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam)
    (hpot : ∀ p ∈ Ioo 0 U, 0 < Real.exp (-D) * p - (1 - Real.exp (-D)) * odds r p)
    (hD0 : 0 ≤ D) (hsv1 : sellQuantile r v < 1)
    (hbeyond : ∀ p ∈ Icc U Uo, pricingPotential (fun _ => 1 - sellQuantile r p) p ≤ D) :
    ∀ p ∈ Icc v Uo, 1 - p * (1 - sellQuantile r p) / (p * Real.exp (-D) +
      (p - 1) * (1 - sellQuantile r p) * (1 - Real.exp (-D))) ≤
        sellQuantile (diminishCurve r D U) p := by
  intro p hp
  rcases lt_or_ge p U with hpU | hpU
  · exact (sellQuantile_diminishCurve hr hc hr0 (by linarith) hvU hlam hl hF hlin hpot hD0 hsv1
      ⟨hp.1, hpU⟩).ge
  · have hsp1 : sellQuantile r p < 1 :=
      (sellQuantile_antitone (r := r) hr0.ge hp.1).trans_lt hsv1
    have hsp0 : 0 ≤ sellQuantile r p := (sellQuantile_mem hc hr0.ge p).1.1
    have hconc : ConcaveOn ℝ (Icc 0 1) (diminishCurve r D U) :=
      (oddsData_diminish hr hc hr0 (by linarith) hvU hlam hl hF hlin hpot hD0).concaveOn_curve
    have hcont : ContinuousOn (diminishCurve r D U) (Icc 0 1) :=
      (oddsData_diminish hr hc hr0 (by linarith) hvU hlam hl hF hlin hpot hD0).continuousOn_curve
    have h0 : 0 ≤ diminishCurve r D U 0 :=
      (oddsData_diminish hr hc hr0 (by linarith) hvU hlam hl hF hlin hpot hD0).curve_zero.ge
    exact (one_sub_formula_nonpos (by linarith [hp.1]) (by linarith) (by linarith)
      (hbeyond p ⟨hpU, hp.2⟩)).trans (sellQuantile_mem hcont h0 p).1.1

/-- **Weighted (E1) integral inequality with Lemma 21.2 discharged.** Under the iteration,
other-buyer, old-buyer, selection (`1 ≤ exp (-D) * (1 + q / odds r q)` on `[v, ub)`), assumed
beyond-cutoff potential (`pricingPotential ≤ D` on `[ub, Uo]`), all-price slack on `[v, Uo]`,
and `Uo ≤ γ'` hypotheses, proves `∫ x in γ'..γ, (exp (-Q x) - exp (-Q γ')) ≤ ∫ x in 1..γ, (∏ i ∈
s, virtualCDF (ρ i) x) * (virtualCDF r x * exp (-Q γ) - virtualCDF (diminishCurve r D ub) x *
exp (-Q γ'))`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §5.3 (Algorithm 2 SUBROUTINE)
and §5.5 (Lemma 20 (E1) and Lemma 21); this conditional curve-level form with assumed
beyond-cutoff potential and `[v, Uo]` slack is derived here. -/
theorem lemma20_E1_step_lower {ι : Type*} (s : Finset ι) (ρ : ι → ℝ → ℝ) {qo qs : ι → ℝ}
    {r : ℝ → ℝ} {κ γs Ds δs vs γ γ' D v lam Uo ub : ℝ}
    (hvs : 1 < vs) (hvv : vs ≤ v) (hvγs : v ≤ γs) (hγ' : 1 < γ') (hγ'γ : γ' < γ)
    (hγ : γ ≤ γs) (hR : R γ' = R γ + D) (hD0 : 0 ≤ D) (hDs : D ≤ Ds) (hδ0 : 0 < δs)
    (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    (hslack : R γ + Real.log (1 + v * sellQuantile r v / (1 - sellQuantile r v)) ≤ R v - δs)
    (hρ1 : ∀ i ∈ s, virtualCDF (ρ i) 1 = 1 - qo i)
    (hqos : ∀ i ∈ s, qo i ≤ qs i) (hqs1 : ∀ i ∈ s, qs i ≤ 1) (hκ : κ ≤ ∏ i ∈ s, (1 - qs i))
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hcap : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ Uo * x)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r (sellQuantile r v))
    (hC1 : ∀ u ∈ Ioo 0 (sellQuantile r v), 1 ≤ rightSlope r u)
    (htop : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope r u ≤ γ)
    (hv1 : 1 < v) (hvub : v < ub) (hubUo : ub ≤ Uo) (hubγ : ub ≤ γ) (hlam : 0 < lam)
    (hF : ∀ p ∈ Ioo 0 Uo, (valueLaw r).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam)
    (hrev : ∀ p ∈ Ioo v Uo, p / (1 + odds r p) < v / (1 + v / lam))
    (hsel : ∀ q ∈ Ico v ub, 1 ≤ Real.exp (-D) * (1 + q / odds r q))
    (hbeyond : ∀ p ∈ Icc ub Uo, pricingPotential (fun _ => 1 - sellQuantile r p) p ≤ D)
    (hslackAll : ∀ p ∈ Icc v Uo, R γ + Real.log (1 + p * (1 - (1 - sellQuantile r p)) /
      (1 - sellQuantile r p)) ≤ R p - δs)
    (hUoγ' : Uo ≤ γ') :
    ∫ x in γ'..γ, (Real.exp (-Q x) - Real.exp (-Q γ')) ≤
      ∫ x in (1 : ℝ)..γ, (∏ i ∈ s, virtualCDF (ρ i) x) *
        (virtualCDF r x * Real.exp (-Q γ) -
          virtualCDF (diminishCurve r D ub) x * Real.exp (-Q γ')) := by
  have hv0 : 0 < v := by linarith
  have hvUo : v < Uo := hvub.trans_le hubUo
  have hr0le : 0 ≤ r 0 := hr0.ge
  have hd0 : 0 < Real.exp (-D) := Real.exp_pos _
  obtain ⟨hYconv, -, -⟩ := OddsCurve.odds_convexOn_Ioo hr hc hr0le hF
  have hYnn : ∀ p, 0 ≤ odds r p := OddsCurve.odds_nonneg hr hc hr0le
  have hgt : ∀ p ∈ Ioo v Uo, p / lam < odds r p := fun p hp =>
    lt_odds_of_rev hlam hv0 hp.1 (hYnn p) (hrev p hp)
  have hpot := hpot_of_selection hlam hv0 hvUo hYconv hlin hgt hvub hubUo hsel hd0
  have hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)) := by
    have := hpot v ⟨hv0, hvub⟩
    rw [hlin v ⟨hv0, le_rfl⟩] at this
    have e : Real.exp (-D) * v - (1 - Real.exp (-D)) * (v / lam) =
        v / lam * (Real.exp (-D) * lam - (1 - Real.exp (-D))) := by field_simp
    rw [e] at this
    exact pos_of_mul_pos_right this (div_pos hv0 hlam).le
  have hFub : ∀ p ∈ Ioo 0 ub, (valueLaw r).real (Iio p) < 1 :=
    fun p hp => hF p ⟨hp.1, hp.2.trans_le hubUo⟩
  have hsv1 : sellQuantile r v < 1 := by
    have hY := (OddsCurve.odds_convexOn_Ioo hr hc hr0le hF).2.2 v ⟨hv0, hvUo⟩
    rw [hlin v ⟨hv0, le_rfl⟩, valueLaw_real_Iio hr hc hr0le] at hY
    by_contra hge
    push Not at hge
    have h1 : sellQuantile r v = 1 := le_antisymm (sellQuantile_mem hc hr0le v).1.2 hge
    rw [h1, sub_self, zero_div] at hY
    have : 0 < v / lam := div_pos hv0 hlam
    linarith
  have hsv0 : 0 < sellQuantile r v := by
    have h := hF v ⟨hv0, hvUo⟩
    rw [valueLaw_real_Iio hr hc hr0le] at h
    linarith
  have hrv : r (sellQuantile r v) = v * sellQuantile r v :=
    (mul_sellQuantile_eq hc hr0le hsv1).symm
  -- the new curve
  have hOD := oddsData_diminish hr hc hr0 hv0 hvub hlam hl hFub hlin hpot hD0
  have htopb : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope (diminishCurve r D ub) u ≤ γ := fun u hu =>
    (rightSlope_le_of_cap hOD.concaveOn_curve hOD.curve_zero.ge
      (fun x hx => by rw [mul_comm]; exact hOD.curve_le_mul hx) hu).trans hubγ
  have hlink := hlink_diminishCurve (Uo := Uo) hr hc hr0 hv1 hvub hlam hl hFub hlin hpot hD0
    hsv1 hbeyond
  have hlower := lemma21_lower_data (γ := γ) (δs := δs) hr hc hr0 hcap hmax hrv ⟨hsv0, hsv1⟩ hvv
    hUoγ' hγ'γ hOD.concaveOn_curve hOD.continuousOn_curve hOD.curve_zero htopb hlink hslackAll
  exact lemma20_E1_step s ρ hvs hvv hvγs hγ' hγ'γ hγ hR hD0 hDs hδ0 hδ1 hκ0 hκ1 hDs_def hslack
    hρ1 hqos hqs1 hκ hr hc hr0 hcap hmax hC1 htop hv1 hvub hubUo hubγ hlam hF hlin hrev hsel
    hUoγ' hlower

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
