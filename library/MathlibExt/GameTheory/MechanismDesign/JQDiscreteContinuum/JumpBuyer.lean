/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.BuyerPotential
public import MathlibExt.GameTheory.MechanismDesign.RightSlopeIntegral
import MathlibExt.GameTheory.MechanismDesign.JQPotentialDiminishMonotone

/-! # Lemma 20 for any positive share, jump buyers included

`lemma20_E1_nonjump` needs `Ψ_k(ū) ≤ ∆_k`, which fails for a buyer in the jump set
(`JQDiscreteContinuumMultiBuyer`). Following Appendix I of Jin, Lu, Qi, Tang and Xiao
(arXiv:1811.00763), Lemma 21 is applied with the support-top data taken at the NEW top `ū` and
the right CDF there, not at the old top:

* `rightQuantile r ū = sup_{p > ū} s(p)` (`= Pr[value > ū]`); `Fu = 1 - rightQuantile`;
  `pricingPotential (fun _ => Fu) ū ≤ ∆` follows from `Ψ ≤ ∆` above `ū` alone
  (`buyerPotential_right_le`, Lemma 37), with no continuity argument.
* If `a = rightQuantile r ū > 0`: `r(a) = ū a` (`rightQuantile_mul`), the threshold is
  `φu = min (inf_{w < a} ∂₊r(w)) ū`, and Main Lemma 4 at `φu` gives `hML4_u`
  (`integral_top_le_of_rightQuantile`). If `a = 0`: prices are at most `ū` and the top data of
  `lemma21_top_data` are used with `ū` in place of the old cap.
* Every threshold `y < φu` has price `p_y = r(q_y)/q_y ≤ ū` (`price_le_of_rightQuantile_le`), so
  Lemma 21.2 (`lemma21_lower_data_gen`) needs the (C2) slack and the DIMINISH link only on
  `[v, ū]`. The (C2) slack of the hybrid instance holds on `(1, ū]` but not above `ū`
  (`SlackInvariant`).
* `hlink_diminishCurve_gen`: the link on `[v, ū]` for any share `∆ ≤ Ψ` on `[v, ū)`: at `p = ū`,
  either `Ψ(ū) ≤ ∆`, or the diminished CDF is nondecreasing on `[v, ū]` and the new atom
  `s̄(ū) = inf_{p < ū} s̄(p)` is at least `1 - F̄(ū)`.
* `lemma20_E1_share`: (E1) for buyer `k` with any positive share `∆_k`, `∆_k ≤ Ψ_k` below `ū`
  and `Ψ_k ≤ ∆_k` above `ū` (the output of `multiBuyer_selection`, for `Ψ_k = buyerPotC r v`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant
open OddsCurve (odds curveOfOdds OddsData)

variable {r : ℝ → ℝ}

/-! ### The right quantile at `ū` -/

/-- `Pr[value > u] = sup_{p > u} s(p)`. -/
noncomputable def rightQuantile (r : ℝ → ℝ) (u : ℝ) : ℝ := sSup (sellQuantile r '' Ioi u)

/-- For `r` continuous on `[0, 1]` with `r(0) ≥ 0` and any `u`, `sellQuantile r '' Ioi u` is
bounded above. -/
theorem bddAbove_sellQuantile_image (hc : ContinuousOn r (Icc 0 1)) (hr0 : 0 ≤ r 0) (u : ℝ) :
    BddAbove (sellQuantile r '' Ioi u) :=
  ⟨1, by rintro _ ⟨p, -, rfl⟩; exact (sellQuantile_mem hc hr0 p).1.2⟩

/-- For `r` continuous on `[0, 1]` with `r(0) ≥ 0` and `u < p`, `sellQuantile r p ≤
rightQuantile r u`. -/
theorem sellQuantile_le_rightQuantile (hc : ContinuousOn r (Icc 0 1)) (hr0 : 0 ≤ r 0)
    {u p : ℝ} (hp : u < p) : sellQuantile r p ≤ rightQuantile r u :=
  le_csSup (bddAbove_sellQuantile_image hc hr0 u) ⟨p, hp, rfl⟩

/-- For `r` continuous on `[0, 1]` with `r(0) ≥ 0` and any `u`, `0 ≤ rightQuantile r u`. -/
theorem rightQuantile_nonneg (hc : ContinuousOn r (Icc 0 1)) (hr0 : 0 ≤ r 0) (u : ℝ) :
    0 ≤ rightQuantile r u :=
  (sellQuantile_mem hc hr0 (u + 1)).1.1.trans
    (sellQuantile_le_rightQuantile hc hr0 (show u < u + 1 by linarith))

/-- For `r(0) ≥ 0` and any `u`, `rightQuantile r u ≤ sellQuantile r u`. -/
theorem rightQuantile_le (hr0 : 0 ≤ r 0) (u : ℝ) : rightQuantile r u ≤ sellQuantile r u :=
  csSup_le ⟨sellQuantile r (u + 1), u + 1, show u < u + 1 by linarith, rfl⟩
    (by rintro _ ⟨p, hp, rfl⟩; exact sellQuantile_antitone hr0 (le_of_lt hp))

/-- **The right quantile sells exactly at `ū`**: `r(a) = ū a` when `0 < a < 1`. -/
theorem mul_eq_of_rightQuantile (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (hr0 : 0 ≤ r 0) {u a : ℝ} (hupa : ∀ p, u < p → sellQuantile r p ≤ a)
    (hale : a ≤ sellQuantile r u) (ha0 : 0 < a) (ha1 : a < 1) : r a = u * a := by
  have hge : u * a ≤ r a := by
    have hs := sellQuantile_mem hc hr0 u
    have h := (mem_sellSet_of_le hr hr0 hs ha0 hale).2
    linarith
  apply le_antisymm _ hge
  by_contra hlt
  push Not at hlt
  have hra : u < r a / a := by rw [lt_div_iff₀ ha0]; linarith
  have hup : u < (u + r a / a) / 2 := by linarith
  have hpa : (u + r a / a) / 2 * a < r a := by
    have : (u + r a / a) / 2 < r a / a := by linarith
    rwa [lt_div_iff₀ ha0] at this
  have h1 : a ≤ sellQuantile r ((u + r a / a) / 2) :=
    le_csSup (bddAbove_sellSet _) ⟨⟨ha0.le, ha1.le⟩, hpa.le⟩
  have heq : sellQuantile r ((u + r a / a) / 2) = a := le_antisymm (hupa _ hup) h1
  have := mul_sellQuantile_eq hc hr0 (show sellQuantile r ((u + r a / a) / 2) < 1 by
    rw [heq]; exact ha1)
  rw [heq] at this
  linarith

/-- **Prices at quantiles above the right quantile are at most `ū`.** -/
theorem price_le_of_rightQuantile_le (hc : ContinuousOn r (Icc 0 1)) (hr0 : 0 ≤ r 0)
    {u a q : ℝ} (hupa : ∀ p, u < p → sellQuantile r p ≤ a) (ha1 : a < 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (haq : a ≤ q) : r q / q ≤ u := by
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hP⟩ : ∃ P, P = r q / q := ⟨_, rfl⟩
  rw [← hP] at hlt
  have hPq : P * q = r q := by rw [hP, div_mul_cancel₀ _ hq0.ne']
  have h1 : q ≤ sellQuantile r P := le_csSup (bddAbove_sellSet P) ⟨⟨hq0.le, hq1⟩, hPq.le⟩
  have h2 : sellQuantile r P ≤ a := hupa P hlt
  have hqa : q = a := le_antisymm (h1.trans h2) haq
  have hsP : sellQuantile r P = a := le_antisymm h2 (by rw [← hqa]; exact h1)
  have hum : u < (u + P) / 2 := by linarith
  have hmP : (u + P) / 2 ≤ P := by linarith
  have hsm : sellQuantile r ((u + P) / 2) = a :=
    le_antisymm (hupa _ hum) (by rw [← hsP]; exact sellQuantile_antitone hr0 hmP)
  have e1 := mul_sellQuantile_eq hc hr0 (show sellQuantile r ((u + P) / 2) < 1 by
    rw [hsm]; exact ha1)
  rw [hsm] at e1
  have ha0 : 0 < a := by rw [← hqa]; exact hq0
  have e2 : P * a = r a := by rw [← hqa]; exact hPq
  have : (u + P) / 2 = P := mul_right_cancel₀ ha0.ne' (e1.trans e2.symm)
  linarith

/-- With no mass above `ū`, prices are at most `ū`. -/
theorem cap_of_rightQuantile_zero (hr0 : r 0 = 0) {u : ℝ}
    (hupa : ∀ p, u < p → sellQuantile r p ≤ 0) : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ u * x := by
  intro x hx
  by_contra h
  push Not at h
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rw [← hx0, hr0, mul_zero] at h
    exact lt_irrefl _ h
  · have hP : u < r x / x := by rw [lt_div_iff₀ hx0]; linarith
    have h1 : x ≤ sellQuantile r (r x / x) :=
      le_csSup (bddAbove_sellSet _) ⟨hx, by rw [div_mul_cancel₀ _ hx0.ne']⟩
    linarith [hupa _ hP]

/-- **Lemma 37 at the new top.** If `Ψ(p) ≤ ∆` for every `p > ū` (with `s(p) < 1` there), the
right quantile `a` satisfies `ū a ≤ (e^∆ - 1)(1 - a)`, i.e. `Ψ(ū⁺) ≤ ∆`. -/
theorem rightQuantile_bound (hc : ContinuousOn r (Icc 0 1)) (hr0 : 0 ≤ r 0) {u D : ℝ}
    (hu : 0 < u) (hD0 : 0 ≤ D) (hs1 : ∀ p, u < p → sellQuantile r p < 1)
    (hbey : ∀ p, u < p → pricingPotential (fun _ => 1 - sellQuantile r p) p ≤ D) :
    rightQuantile r u * u ≤ (Real.exp D - 1) * (1 - rightQuantile r u) := by
  have hK : 0 ≤ Real.exp D - 1 := by linarith [Real.add_one_le_exp D]
  have hT : rightQuantile r u ≤ (Real.exp D - 1) / (u + (Real.exp D - 1)) := by
    refine csSup_le ⟨sellQuantile r (u + 1), u + 1, show u < u + 1 by linarith, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    have hp' : u < p := hp
    have ht1 := hs1 p hp'
    have ht0 := (sellQuantile_mem hc hr0 p).1.1
    have h := hbey p hp'
    simp only [pricingPotential, sub_sub_cancel] at h
    have hX : 0 < 1 + p * (sellQuantile r p / (1 - sellQuantile r p)) := by
      have : 0 ≤ p * (sellQuantile r p / (1 - sellQuantile r p)) :=
        mul_nonneg (by linarith) (div_nonneg ht0 (by linarith))
      linarith
    have he := Real.exp_le_exp.2 h
    rw [Real.exp_log hX] at he
    have h1 : p * sellQuantile r p ≤ (Real.exp D - 1) * (1 - sellQuantile r p) := by
      have h2 : p * (sellQuantile r p / (1 - sellQuantile r p)) ≤ Real.exp D - 1 := by linarith
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)] at h2
      exact h2
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hp'.le ht0]
  rw [le_div_iff₀ (by linarith)] at hT
  linarith

/-- For `u > 0`, `0 ≤ a < 1`, and `a * u ≤ (Real.exp D - 1) * (1 - a)`, `pricingPotential (fun _
=> 1 - a) u ≤ D`. -/
theorem buyerPotential_right_le {u D a : ℝ} (hu : 0 < u) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb : a * u ≤ (Real.exp D - 1) * (1 - a)) : pricingPotential (fun _ => 1 - a) u ≤ D := by
  rw [pricingPotential_eq_log, sub_sub_cancel]
  have h1a : 0 < 1 - a := by linarith
  have hy : u * a / (1 - a) ≤ Real.exp D - 1 := by
    rw [div_le_iff₀ h1a]; linarith
  have hpos : 0 < 1 + u * a / (1 - a) := by
    have : 0 ≤ u * a / (1 - a) := div_nonneg (mul_nonneg hu.le ha0) h1a.le
    linarith
  calc Real.log (1 + u * a / (1 - a)) ≤ Real.log (Real.exp D) :=
        Real.log_le_log hpos (by linarith)
    _ = D := Real.log_exp D

/-- Right slopes at least `y` on `(0, a)` put the virtual quantile at `y` above `a`. -/
theorem le_virtualQuantile_of_forall {a y : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (h : ∀ w ∈ Ioo 0 a, y ≤ rightSlope r w) : a ≤ virtualQuantile r y := by
  by_contra hlt
  push Not at hlt
  have hm0 := le_max_right (virtualQuantile r y) 0
  have hm1 := le_max_left (virtualQuantile r y) 0
  have hmax : max (virtualQuantile r y) 0 < a := max_lt hlt ha0
  have hw : (max (virtualQuantile r y) 0 + a) / 2 ∈ Ioo 0 a := ⟨by linarith, by linarith⟩
  have hwle : (max (virtualQuantile r y) 0 + a) / 2 ≤ virtualQuantile r y :=
    le_csSup (bddAbove_insert_virtualSet (r := r) y)
      (mem_insert_of_mem _ ⟨⟨hw.1, by linarith [hw.2]⟩, h _ hw⟩)
  linarith [hwle, hm1, hmax]

/-- For `r` concave and continuous on `[0, 1]` with `r(0) = 0`, `0 < a < 1`, `r a = u * a`, `0 <
φ ≤ γ`, `φ ≤ rightSlope r w` on `(0, a)`, and `rightSlope r a ≤ φ`, `∫ x in φ..γ, (1 -
virtualCDF r x) ≤ (u - φ) * (1 - (1 - a))`. -/
theorem integral_top_le_of_rightQuantile (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0) {u a φ γ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hra : r a = u * a) (hφ0 : 0 < φ) (hφγ : φ ≤ γ)
    (hφw : ∀ w ∈ Ioo 0 a, φ ≤ rightSlope r w) (hsa : rightSlope r a ≤ φ) :
    ∫ x in φ..γ, (1 - virtualCDF r x) ≤ (u - φ) * (1 - (1 - a)) := by
  have hpt : ∀ x, 1 - virtualCDF r x = (virtualLaw r).real (Ici x) := fun x => by
    rw [virtualCDF_eq_one_sub hr]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_of_le hφγ]
  obtain ⟨hint, hid⟩ := integral_virtualTail_threshold hr hc hφ0
  have hmono : ∫ x in Ioc φ γ, (virtualLaw r).real (Ici x) ≤
      ∫ x in Ioi φ, (virtualLaw r).real (Ici x) :=
    setIntegral_mono_set hint (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall Ioc_subset_Ioi_self)
  have hqa : a ≤ virtualQuantile r φ := le_virtualQuantile_of_forall ha0 ha1.le hφw
  have hq1 : virtualQuantile r φ ≤ 1 := virtualQuantile_le_one φ
  have hbound : r (virtualQuantile r φ) - φ * virtualQuantile r φ ≤ r a - φ * a := by
    rcases eq_or_lt_of_le hqa with h | h
    · rw [← h]
    · have hs := hr.slope_le_of_hasDerivWithinAt_Ioi (x := a) (y := virtualQuantile r φ)
        ⟨ha0.le, ha1.le⟩ ⟨(ha0.trans h).le, hq1⟩ h
        (SingleItemPricing.hasDerivWithinAt_rightSlope
          (hr.subset Ioc_subset_Icc_self (convex_Ioc 0 1)) ⟨ha0, ha1⟩)
      rw [slope_def_field, div_le_iff₀ (by linarith)] at hs
      have : rightSlope r a * (virtualQuantile r φ - a) ≤ φ * (virtualQuantile r φ - a) :=
        mul_le_mul_of_nonneg_right hsa (by linarith)
      linarith
  rw [hr0, zero_add] at hid
  have e : (u - φ) * (1 - (1 - a)) = u * a - φ * a := by ring
  linarith

/-! ### Lemma 21 data at the new top -/

/-- For `r` concave and continuous on `[0, 1]` with `r(0) = 0`, `sellQuantile r v ∈ (0, 1)`, `1
≤ rightSlope r u` on `(0, sellQuantile r v)`, `1 < v ≤ ub`, `D ≥ 0`, and `pricingPotential (fun
_ => 1 - sellQuantile r p) p ≤ D` for all `p > ub`, there exist `φu, Fu` with `1 ≤ φu ≤ ub`, `0
< Fu ≤ 1`, `pricingPotential (fun _ => Fu) ub ≤ D`, `∫ x in φu..γ, (1 - virtualCDF r x) ≤ (ub -
φu) * (1 - Fu)` for every `γ ≥ ub`, and for every `y ∈ [1, φu)`, `0 < virtualQuantile r y` and
`r (virtualQuantile r y) / virtualQuantile r y ≤ ub`. -/
theorem lemma21_top_data_new (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (hr0 : r 0 = 0) {v ub D : ℝ}
    (hsv : sellQuantile r v ∈ Ioo (0 : ℝ) 1)
    (hC1 : ∀ u ∈ Ioo 0 (sellQuantile r v), 1 ≤ rightSlope r u)
    (hv1 : 1 < v) (hvub : v ≤ ub) (hD0 : 0 ≤ D)
    (hbey : ∀ p, ub < p → pricingPotential (fun _ => 1 - sellQuantile r p) p ≤ D) :
    ∃ φu Fu : ℝ, 1 ≤ φu ∧ φu ≤ ub ∧ 0 < Fu ∧ Fu ≤ 1 ∧ pricingPotential (fun _ => Fu) ub ≤ D ∧
      (∀ γ, ub ≤ γ → ∫ x in φu..γ, (1 - virtualCDF r x) ≤ (ub - φu) * (1 - Fu)) ∧
      ∀ y ∈ Ico 1 φu, 0 < virtualQuantile r y ∧
        r (virtualQuantile r y) / virtualQuantile r y ≤ ub := by
  have hr0le : 0 ≤ r 0 := hr0.ge
  have hub0 : 0 < ub := by linarith
  have hsub : sellQuantile r ub ≤ sellQuantile r v := sellQuantile_antitone hr0le hvub
  have hale : rightQuantile r ub ≤ sellQuantile r ub := rightQuantile_le hr0le ub
  have ha1 : rightQuantile r ub < 1 := (hale.trans hsub).trans_lt hsv.2
  have hupa : ∀ p, ub < p → sellQuantile r p ≤ rightQuantile r ub := fun p hp =>
    sellQuantile_le_rightQuantile hc hr0le hp
  have hs1 : ∀ p, ub < p → sellQuantile r p < 1 := fun p hp => (hupa p hp).trans_lt ha1
  have hb := rightQuantile_bound hc hr0le hub0 hD0 hs1 hbey
  rcases eq_or_lt_of_le (rightQuantile_nonneg hc hr0le ub) with ha | ha
  · -- no mass above `ū`: prices are at most `ū`
    have hcap := cap_of_rightQuantile_zero hr0 (u := ub) (fun p hp => by rw [ha]; exact hupa p hp)
    obtain ⟨h1, h2, h3, h4⟩ := lemma21_top_data hr hr0le hcap hsv hC1 hD0
    refine ⟨topVirtual r, 1, h1, h2, one_pos, le_rfl, h3, fun γ _ => h4 γ, fun y hy => ?_⟩
    have hbdd : BddAbove (rightSlope r '' Ioo 0 1) :=
      ⟨ub, by rintro _ ⟨w, hw, rfl⟩; exact rightSlope_le_of_cap hr hr0le hcap hw⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, hyw⟩ := exists_lt_of_lt_csSup
      (⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ : (rightSlope r '' Ioo 0 1).Nonempty) hy.2
    have hqy0 : 0 < virtualQuantile r y :=
      hw.1.trans_le (le_csSup (bddAbove_insert_virtualSet y) (mem_insert_of_mem _ ⟨hw, hyw.le⟩))
    refine ⟨hqy0, ?_⟩
    rw [div_le_iff₀ hqy0]
    exact hcap _ ⟨hqy0.le, virtualQuantile_le_one y⟩
  · -- mass above `ū`
    set a := rightQuantile r ub with ha_def
    have hra : r a = ub * a := mul_eq_of_rightQuantile hr hc hr0le hupa hale ha ha1
    have hav : a ≤ sellQuantile r v := hale.trans hsub
    have hsl1 : ∀ w ∈ Ioo 0 a, 1 ≤ rightSlope r w := fun w hw =>
      hC1 w ⟨hw.1, hw.2.trans_le hav⟩
    have hne : (rightSlope r '' Ioo 0 a).Nonempty := ⟨_, ⟨a / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
    have hbddb : BddBelow (rightSlope r '' Ioo 0 a) :=
      ⟨1, by rintro _ ⟨w, hw, rfl⟩; exact hsl1 w hw⟩
    set φu := min (sInf (rightSlope r '' Ioo 0 a)) ub with hφu_def
    have hφ1 : 1 ≤ φu :=
      le_min (le_csInf hne (by rintro _ ⟨w, hw, rfl⟩; exact hsl1 w hw)) (by linarith)
    have hφub : φu ≤ ub := min_le_right _ _
    have hφw : ∀ w ∈ Ioo 0 a, φu ≤ rightSlope r w := fun w hw =>
      (min_le_left _ _).trans (csInf_le hbddb ⟨w, hw, rfl⟩)
    have hsa_ub : rightSlope r a ≤ ub := by
      have := rightSlope_le_slope_left hr le_rfl ha ha1
      rw [slope_def_field, hr0, sub_zero, sub_zero, hra, mul_div_assoc, div_self ha.ne',
        mul_one] at this
      exact this
    have hsa : rightSlope r a ≤ φu :=
      le_min (le_csInf hne (by
        rintro _ ⟨w, hw, rfl⟩
        exact antitoneOn_rightSlope hr ⟨hw.1, hw.2.trans ha1⟩ ⟨ha, ha1⟩ hw.2.le)) hsa_ub
    refine ⟨φu, 1 - a, hφ1, hφub, by linarith, by linarith,
      buyerPotential_right_le hub0 ha.le ha1 hb, fun γ hγ =>
        integral_top_le_of_rightQuantile hr hc hr0 ha ha1 hra (by linarith) (hφub.trans hγ) hφw hsa,
      fun y hy => ?_⟩
    have hqa : a ≤ virtualQuantile r y :=
      le_virtualQuantile_of_forall ha ha1.le fun w hw => hy.2.le.trans (hφw w hw)
    have hqy0 : 0 < virtualQuantile r y := ha.trans_le hqa
    exact ⟨hqy0, price_le_of_rightQuantile_le hc hr0le hupa ha1 hqy0
      (virtualQuantile_le_one y) hqa⟩

/-- For concave continuous `r, rb` on `[0, 1]` with `r(0) = rb(0) = 0`, `r` maximized at
`sellQuantile r v ∈ (0, 1)` with `r (sellQuantile r v) = v * sellQuantile r v`, `vs ≤ v`, `P ≤
γ' < γ`, `rightSlope rb ≤ γ` on `(0, 1)`, every `y ∈ [1, Y0)` having `0 < virtualQuantile r y`
and `r (virtualQuantile r y) / virtualQuantile r y ≤ P`, and for every `p ∈ [v, P]` both `1 - p
* (1 - sellQuantile r p) / (p * exp (-D) + (p - 1) * (1 - sellQuantile r p) * (1 - exp (-D))) ≤
sellQuantile rb p` and `R γ + log (1 + p * sellQuantile r p / (1 - sellQuantile r p)) ≤ R p -
δs`, produces for every `y ∈ [1, Y0)` witnesses `p, φ', Fp, Fp'` satisfying `vs ≤ p ≤ γ'`, `y ≤
φ' ≤ γ`, `0 < Fp ≤ 1`, `Fp' = p * Fp / (p * exp (-D) + (p - 1) * Fp * (1 - exp (-D)))`, `(γ - y)
- (p - y) * (1 - Fp) ≤ ∫ x in y..γ, virtualCDF r x`, `virtualCDF rb x ≤ Fp'` on `(y, φ')`, `∫ x
in φ'..γ, virtualCDF rb x ≤ (γ - φ') - (p - φ') * (1 - Fp')`, and `R γ + log (1 + p * (1 - Fp) /
Fp) ≤ R p - δs`. -/
theorem lemma21_lower_data_gen {rb : ℝ → ℝ} {v P Y0 γ γ' D vs δs : ℝ}
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r (sellQuantile r v))
    (hrv : r (sellQuantile r v) = v * sellQuantile r v)
    (hsv : sellQuantile r v ∈ Ioo (0 : ℝ) 1) (hvs : vs ≤ v)
    (hPγ' : P ≤ γ') (hγ'γ : γ' < γ)
    (hrb : ConcaveOn ℝ (Icc 0 1) rb) (hcb : ContinuousOn rb (Icc 0 1)) (hrb0 : rb 0 = 0)
    (htopb : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope rb u ≤ γ)
    (hY0 : ∀ y ∈ Ico 1 Y0, 0 < virtualQuantile r y ∧
      r (virtualQuantile r y) / virtualQuantile r y ≤ P)
    (hlink : ∀ p ∈ Icc v P, 1 - p * (1 - sellQuantile r p) / (p * Real.exp (-D) +
      (p - 1) * (1 - sellQuantile r p) * (1 - Real.exp (-D))) ≤ sellQuantile rb p)
    (hslack : ∀ p ∈ Icc v P, R γ + Real.log (1 + p * (1 - (1 - sellQuantile r p)) /
      (1 - sellQuantile r p)) ≤ R p - δs) :
    ∀ y ∈ Ico 1 Y0,
      ∃ (p φ' Fp Fp' : ℝ),
        vs ≤ p ∧ p ≤ γ' ∧ y ≤ φ' ∧ φ' ≤ γ ∧ 0 < Fp ∧ Fp ≤ 1 ∧
        Fp' = p * Fp / (p * Real.exp (-D) + (p - 1) * Fp * (1 - Real.exp (-D))) ∧
        (γ - y) - (p - y) * (1 - Fp) ≤ ∫ x in y..γ, virtualCDF r x ∧
        (∀ x ∈ Ioo y φ', virtualCDF rb x ≤ Fp') ∧
        ∫ x in φ'..γ, virtualCDF rb x ≤ (γ - φ') - (p - φ') * (1 - Fp') ∧
        R γ + Real.log (1 + p * (1 - Fp) / Fp) ≤ R p - δs := by
  intro y hy
  have hy0 : 0 < y := by linarith [hy.1]
  have hr0le : 0 ≤ r 0 := hr0.ge
  set q := sellQuantile r v with hqdef
  set qy := virtualQuantile r y with hqy
  have hqy0 : 0 < qy := (hY0 y hy).1
  -- `q_y ≤ q`: past the maximizer, right slopes are `≤ 0 < y`
  have hqyq : qy ≤ q := by
    refine csSup_le (insert_nonempty _ _) ?_
    rintro w' (rfl | ⟨hw', hle⟩)
    · exact hsv.1.le
    · by_contra hgt
      push Not at hgt
      have hs := rightSlope_le_slope_left hr hsv.1.le hgt hw'.2
      have : slope r q w' ≤ 0 := by
        rw [slope_def_field]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hmax w' ⟨hw'.1.le, hw'.2.le⟩])
          (by linarith)
      linarith
  -- the price at `q_y`
  set p := r qy / qy with hp
  have hmaxy := fun x hx => sub_mul_le_virtualQuantile hr hc hy0 (x := x) hx
  have hpy : y ≤ p := by
    have := hmaxy 0 ⟨le_rfl, zero_le_one⟩
    rw [hr0] at this
    rw [hp, le_div_iff₀ hqy0]; linarith
  have hpv : v ≤ p := by
    have hmem : q ∈ sellSet r (r q / q) :=
      ⟨⟨hsv.1.le, hsv.2.le⟩, by rw [div_mul_cancel₀ _ hsv.1.ne']⟩
    have := (mem_sellSet_of_le hr hr0le hmem hqy0 hqyq).2
    rw [hrv, mul_div_assoc, div_self hsv.1.ne', mul_one] at this
    rw [hp, le_div_iff₀ hqy0]; linarith
  have hqy1 : qy ≤ 1 := virtualQuantile_le_one y
  have hpP : p ≤ P := (hY0 y hy).2
  -- the old sale probability at `p`
  have hsp_ge : qy ≤ sellQuantile r p :=
    le_csSup (bddAbove_sellSet p) ⟨⟨hqy0.le, hqy1⟩, by rw [hp, div_mul_cancel₀ _ hqy0.ne']⟩
  have hsp_lt : sellQuantile r p < 1 :=
    (sellQuantile_antitone (r := r) hr0le hpv).trans_lt hsv.2
  set Fp := 1 - sellQuantile r p with hFp
  refine ⟨p, y, Fp, p * Fp / (p * Real.exp (-D) + (p - 1) * Fp * (1 - Real.exp (-D))),
    hvs.trans hpv, hpP.trans hPγ', le_rfl, by linarith [hpy, hpP], by rw [hFp]; linarith,
    by rw [hFp]; linarith [hqy0, hsp_ge], rfl, ?_, fun x hx => absurd hx.2 (not_lt.2 hx.1.le), ?_,
    ?_⟩
  · -- old curve
    have h := integral_virtualCDF_ge hr hc hy0 (show y ≤ γ by linarith)
    rw [hr0, sub_zero] at h
    have e : r qy - y * qy = (p - y) * qy := by rw [hp]; field_simp
    have : (p - y) * qy ≤ (p - y) * (1 - Fp) := by
      rw [hFp, sub_sub_cancel]; exact mul_le_mul_of_nonneg_left hsp_ge (by linarith)
    linarith
  · -- new curve
    have hyγ : y ≤ γ := by linarith
    rw [integral_virtualCDF_eq_of_le hrb hcb hy0 hyγ htopb, hrb0, sub_zero]
    set sb := sellQuantile rb p
    have hsb := sellQuantile_mem hcb hrb0.ge p
    have hm := sub_mul_le_virtualQuantile hrb hcb hy0 hsb.1
    have hl := hlink p ⟨hpv, hpP⟩
    have : (p - y) * (1 - p * Fp / (p * Real.exp (-D) + (p - 1) * Fp * (1 - Real.exp (-D)))) ≤
        (p - y) * sb := mul_le_mul_of_nonneg_left hl (by linarith)
    have : p * sb ≤ rb sb := hsb.2
    nlinarith
  · -- the (C2) slack at `p`
    have := hslack p ⟨hpv, hpP⟩
    rwa [← hFp] at this

/-! ### The DIMINISH link on `[v, ū]` -/

/-- For `r` concave and continuous on `[0, 1]` with `r(0) = 0`, `1 < v < U`, `lam > 0`, `exp
(-D) * lam - (1 - exp (-D)) > 0`, `(valueLaw r).real (Iio p) < 1` on `(0, U)`, `odds r p = p /
lam` on `(0, v]`, `exp (-D) * p - (1 - exp (-D)) * odds r p > 0` on `(0, U)`, `D ≥ 0`,
`sellQuantile r v < 1`, and `buyerPot r` antitone on `[v, U]`, every `p ∈ [v, U]` satisfies `1 -
p * (1 - sellQuantile r p) / (p * exp (-D) + (p - 1) * (1 - sellQuantile r p) * (1 - exp (-D)))
≤ sellQuantile (diminishCurve r D U) p`. -/
theorem hlink_diminishCurve_gen {lam v U D : ℝ}
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hv1 : 1 < v) (hvU : v < U) (hlam : 0 < lam)
    (hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)))
    (hF : ∀ p ∈ Ioo 0 U, (valueLaw r).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam)
    (hpot : ∀ p ∈ Ioo 0 U, 0 < Real.exp (-D) * p - (1 - Real.exp (-D)) * odds r p)
    (hD0 : 0 ≤ D) (hsv1 : sellQuantile r v < 1)
    (hanti : AntitoneOn (buyerPot r) (Icc v U)) :
    ∀ p ∈ Icc v U, 1 - p * (1 - sellQuantile r p) / (p * Real.exp (-D) +
      (p - 1) * (1 - sellQuantile r p) * (1 - Real.exp (-D))) ≤
        sellQuantile (diminishCurve r D U) p := by
  have hv0 : 0 < v := by linarith
  have hr0le : 0 ≤ r 0 := hr0.ge
  have hOD := oddsData_diminish hr hc hr0 hv0 hvU hlam hl hF hlin hpot hD0
  have hsp : ∀ p, v ≤ p → sellQuantile r p < 1 := fun p hp =>
    (sellQuantile_antitone (r := r) hr0le hp).trans_lt hsv1
  have hsp0 : ∀ p, 0 ≤ sellQuantile r p := fun p => (sellQuantile_mem hc hr0le p).1.1
  intro p hp
  rcases lt_or_eq_of_le hp.2 with hpU | hpU
  · exact (sellQuantile_diminishCurve hr hc hr0 hv0 hvU hlam hl hF hlin hpot hD0 hsv1
      ⟨hp.1, hpU⟩).ge
  rw [hpU]
  have hU0 : 0 < U := by linarith
  have hsU1 := hsp U hvU.le
  have hsU0 := hsp0 U
  by_cases hle : pricingPotential (fun _ => 1 - sellQuantile r U) U ≤ D
  · exact (one_sub_formula_nonpos (by linarith) (by linarith) (by linarith) hle).trans
      (sellQuantile_mem hOD.continuousOn_curve hOD.curve_zero.ge U).1.1
  push Not at hle
  rw [← diminishCDF]
  -- the diminished CDF is nondecreasing on `[v, U]`
  have hmono : MonotoneOn (fun p => diminishCDF D p (1 - sellQuantile r p)) (Icc v U) :=
    monotoneOn_of_antitoneOn_pricingPotential (F := fun p => 1 - sellQuantile r p)
      (fun p hp => lt_of_lt_of_le hv0 hp.1)
      (fun p hp => by linarith [hsp p hp.1]) (fun p hp => by linarith [hsp0 p])
      (fun x hx y hy hxy => hanti hx hy hxy)
      (fun x hx => hle.le.trans (hanti hx ⟨hvU.le, le_rfl⟩ hx.2)) (fun _ _ => rfl)
  have hbound : ∀ p ∈ Ico v U, 1 - diminishCDF D U (1 - sellQuantile r U) ≤
      sellQuantile (diminishCurve r D U) p := by
    intro p hp
    rw [sellQuantile_diminishCurve hr hc hr0 hv0 hvU hlam hl hF hlin hpot hD0 hsv1 hp,
      ← diminishCDF]
    have hm : diminishCDF D p (1 - sellQuantile r p) ≤ diminishCDF D U (1 - sellQuantile r U) :=
      hmono ⟨hp.1, hp.2.le⟩ ⟨hvU.le, le_rfl⟩ hp.2.le
    linarith
  -- the new atom at `U` is the infimum of the new sale probabilities below `U`
  have htop := hOD.sellQuantile_curve_top
  change 1 - diminishCDF D U (1 - sellQuantile r U) ≤ sellQuantile (curveOfOdds U fun p =>
    JQTopAtom.topOdds (1 - Real.exp (-D)) (Real.exp (-D)) p (odds r p)) U
  rw [htop]
  refine le_csInf ⟨_, ⟨U / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  change _ ≤ 1 / (1 + JQTopAtom.topOdds (1 - Real.exp (-D)) (Real.exp (-D)) p (odds r p))
  rw [← hOD.sellQuantile_curve hp]
  rcases le_or_gt v p with hvp | hpv
  · exact hbound p ⟨hvp, hp.2⟩
  · exact (hbound v ⟨le_rfl, hvU⟩).trans
      (sellQuantile_antitone (r := curveOfOdds U fun p =>
        JQTopAtom.topOdds (1 - Real.exp (-D)) (Real.exp (-D)) p (odds r p))
        hOD.curve_zero.ge hpv.le)

/-- The new buyer's potential is the old one minus `∆` on `[v, ū)`. -/
theorem buyerPot_diminishCurve {lam v U D : ℝ}
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hv0 : 0 < v) (hvU : v < U) (hlam : 0 < lam)
    (hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)))
    (hF : ∀ p ∈ Ioo 0 U, (valueLaw r).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam)
    (hpot : ∀ p ∈ Ioo 0 U, 0 < Real.exp (-D) * p - (1 - Real.exp (-D)) * odds r p)
    (hD0 : 0 ≤ D) (hsv1 : sellQuantile r v < 1) {p : ℝ} (hp : p ∈ Ico v U)
    (hDp : D ≤ buyerPot r p) :
    buyerPot (diminishCurve r D U) p = buyerPot r p - D := by
  have hr0le : 0 ≤ r 0 := hr0.ge
  have hsp1 : sellQuantile r p < 1 := (sellQuantile_antitone (r := r) hr0le hp.1).trans_lt hsv1
  have hsp0 : 0 ≤ sellQuantile r p := (sellQuantile_mem hc hr0le p).1.1
  have hp0 : 0 < p := hv0.trans_le hp.1
  unfold buyerPot at hDp ⊢
  rw [sellQuantile_diminishCurve hr hc hr0 hv0 hvU hlam hl hF hlin hpot hD0 hsv1 hp,
    sub_sub_cancel]
  exact pricingPotential_sub_of_le (F := fun _ => 1 - sellQuantile r p) hp0
    (show (0 : ℝ) < 1 - sellQuantile r p by linarith)
    (show 1 - sellQuantile r p ≤ 1 by linarith) hDp rfl

/-! ### (E1) for any positive share -/

/-- Given iteration parameters `1 < vs ≤ v ≤ γs`, `1 < γ' < γ ≤ γs`, `R γ' = R γ + D`, `0 < D ≤
Ds = (vs - 1) / (3 * γs^2) * κ * δs`, `0 < δs ≤ 1 / 2`, `0 < κ ≤ 1`, other buyers `ρ i` with
`virtualCDF (ρ i) 1 = 1 - qo i` and `qo i ≤ qs i ≤ 1` for `i ∈ s` and `κ ≤ ∏ i ∈ s, (1 - qs i)`,
old buyer `r` concave and continuous on `[0, 1]` with `r(0) = 0`, maximized at `sellQuantile r
v`, `1 ≤ rightSlope r u` for `u ∈ (0, sellQuantile r v)`, `rightSlope r ≤ γ` on `(0, 1)`, `lam >
0`, `(valueLaw r).real (Iio p) < 1` on `(0, ub)`, `odds r p = p / lam` on `(0, v]`, `p / (1 +
odds r p) < v / (1 + v / lam)` for `p ∈ (v, ub)`, `1 < v < ub ≤ γ'`, selection `D ≤ buyerPotC r
v q` (`q < ub`) and `buyerPotC r v p ≤ D` (`p > ub`), and slack `R γ + log (1 + p * sellQuantile
r p / (1 - sellQuantile r p)) ≤ R p - δs` for `p ∈ [v, ub]`, proves `∫ x in γ'..γ, (exp (-Q x) -
exp (-Q γ')) ≤ ∫ x in 1..γ, (∏ i ∈ s, virtualCDF (ρ i) x) * (virtualCDF r x * exp (-Q γ) -
virtualCDF (diminishCurve r D ub) x * exp (-Q γ'))`. -/
theorem lemma20_E1_share {ι : Type*} (s : Finset ι) (ρ : ι → ℝ → ℝ) {qo qs : ι → ℝ}
    {κ γs Ds δs vs γ γ' D v lam ub : ℝ}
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
    (hv1 : 1 < v) (hvub : v < ub) (hubγ' : ub ≤ γ') (hlam : 0 < lam)
    (hF : ∀ p ∈ Ioo 0 ub, (valueLaw r).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam)
    (hrev : ∀ p ∈ Ioo v ub, p / (1 + odds r p) < v / (1 + v / lam))
    (hshare_sel : ∀ q, q < ub → D ≤ buyerPotC r v q)
    (hshare_beyond : ∀ p, ub < p → buyerPotC r v p ≤ D)
    (hslackAll : ∀ p ∈ Icc v ub, R γ + Real.log (1 + p * (1 - (1 - sellQuantile r p)) /
      (1 - sellQuantile r p)) ≤ R p - δs) :
    ∫ x in γ'..γ, (Real.exp (-Q x) - Real.exp (-Q γ')) ≤
      ∫ x in (1 : ℝ)..γ, (∏ i ∈ s, virtualCDF (ρ i) x) *
        (virtualCDF r x * Real.exp (-Q γ) -
          virtualCDF (diminishCurve r D ub) x * Real.exp (-Q γ')) := by
  have hv0 : 0 < v := by linarith
  have hr0le : 0 ≤ r 0 := hr0.ge
  have hd0 : 0 < Real.exp (-D) := Real.exp_pos _
  have hubγ : ub ≤ γ := hubγ'.trans hγ'γ.le
  obtain ⟨hYconv, -, hYeq⟩ := OddsCurve.odds_convexOn_Ioo hr hc hr0le hF
  have hYnn : ∀ p, 0 ≤ odds r p := OddsCurve.odds_nonneg hr hc hr0le
  have hgt : ∀ p ∈ Ioo v ub, p / lam < odds r p := fun p hp =>
    lt_odds_of_rev hlam hv0 hp.1 (hYnn p) (hrev p hp)
  -- the old monopoly quantile is in `(0, 1)`
  have hsv1 : sellQuantile r v < 1 := by
    have hY := hYeq v ⟨hv0, hvub⟩
    rw [hlin v ⟨hv0, le_rfl⟩, valueLaw_real_Iio hr hc hr0le] at hY
    by_contra hge
    push Not at hge
    have h1 : sellQuantile r v = 1 := le_antisymm (sellQuantile_mem hc hr0le v).1.2 hge
    rw [h1, sub_self, zero_div] at hY
    have : 0 < v / lam := div_pos hv0 hlam
    linarith
  have hsv0 : 0 < sellQuantile r v := by
    have h := hF v ⟨hv0, hvub⟩
    rw [valueLaw_real_Iio hr hc hr0le] at h
    linarith
  have hrv : r (sellQuantile r v) = v * sellQuantile r v :=
    (mul_sellQuantile_eq hc hr0le hsv1).symm
  -- the selection invariant in odds form, and the potential bound
  have hsel : ∀ q ∈ Ico v ub, 1 ≤ Real.exp (-D) * (1 + q / odds r q) := by
    intro q hq
    have hq0 : 0 < q := hv0.trans_le hq.1
    have hFq := hF q ⟨hq0, hq.2⟩
    rw [valueLaw_real_Iio hr hc hr0le] at hFq
    have hs1q : sellQuantile r q < 1 :=
      (sellQuantile_antitone (r := r) hr0le hq.1).trans_lt hsv1
    have h := hshare_sel q hq.2
    rw [buyerPotC, max_eq_left hq.1] at h
    exact sel_of_le_buyerPot hr hc hr0le hq0.le (by linarith) hs1q h
  have hpot := hpot_of_selection hlam hv0 hvub hYconv hlin hgt hvub le_rfl hsel hd0
  have hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)) := by
    have := hpot v ⟨hv0, hvub⟩
    rw [hlin v ⟨hv0, le_rfl⟩] at this
    have e : Real.exp (-D) * v - (1 - Real.exp (-D)) * (v / lam) =
        v / lam * (Real.exp (-D) * lam - (1 - Real.exp (-D))) := by field_simp
    rw [e] at this
    exact pos_of_mul_pos_right this (div_pos hv0 hlam).le
  -- beyond `ū`
  have hbey : ∀ p, ub < p → pricingPotential (fun _ => 1 - sellQuantile r p) p ≤ D := by
    intro p hp
    have h := hshare_beyond p hp
    rw [buyerPotC, max_eq_left (hvub.trans hp).le] at h
    exact h
  -- the link on `[v, ū]`
  have hanti : AntitoneOn (buyerPot r) (Icc v ub) :=
    (antitoneOn_buyerPot hr hc hr0le hv0 hsv1 hmax).mono fun p hp => hp.1
  have hlink := hlink_diminishCurve_gen hr hc hr0 hv1 hvub hlam hl hF hlin hpot hDpos.le hsv1
    hanti
  -- Lemma 21's data at the new top
  obtain ⟨φu, Fu, hφ1, hφub, hFu0, hFu1, hpotu, hML4, hY0⟩ :=
    lemma21_top_data_new hr hc hr0 ⟨hsv0, hsv1⟩ hC1 hv1 hvub.le hDpos.le hbey
  have hOD := oddsData_diminish hr hc hr0 hv0 hvub hlam hl hF hlin hpot hDpos.le
  have htopb : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope (diminishCurve r D ub) u ≤ γ := fun u hu =>
    (rightSlope_le_of_cap hOD.concaveOn_curve hOD.curve_zero.ge
      (fun x hx => by rw [mul_comm]; exact hOD.curve_le_mul hx) hu).trans hubγ
  have hlower := lemma21_lower_data_gen (rb := diminishCurve r D ub) (γ := γ) (δs := δs)
    (Y0 := φu) hr hc hr0 hmax hrv ⟨hsv0, hsv1⟩ hvv hubγ' hγ'γ hOD.concaveOn_curve
    hOD.continuousOn_curve hOD.curve_zero htopb hY0 hlink hslackAll
  have hslack : R γ + Real.log (1 + v * sellQuantile r v / (1 - sellQuantile r v)) ≤
      R v - δs := by
    have := hslackAll v ⟨le_rfl, hvub.le⟩
    rwa [sub_sub_cancel] at this
  exact lemma20_E1_diminish s ρ hvs hvv hvγs hγ' hγ'γ hγ hR hDpos.le hDs hδ0 hδ1 hκ0 hκ1
    hDs_def hslack hρ1 hqos hqs1 hκ hr hc hr0 hmax hC1 htop hv1 hvub hubγ hlam hl hF hlin hrev
    hpot (by linarith) hubγ' hφ1 hφub hFu0 hFu1 hpotu (hML4 γ hubγ) hlower

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
