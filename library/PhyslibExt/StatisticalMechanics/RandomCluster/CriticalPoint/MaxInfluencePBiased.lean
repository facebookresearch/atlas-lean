/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.MaxInfluenceHalf
public import CSLibExt.Complexity.BooleanFunctions.KKL.NearHalfBKKKL
public import CSLibExt.Complexity.BooleanFunctions.KKL.PBiasedKKLImplications
public import CSLibExt.Complexity.BooleanFunctions.KKL.FSRhoOptimise

/-!
# Maximal influence for biased product measures

KKL-type lower bounds on the maximal influence under the `p`-biased product measure, with an
explicit correction term and conditional sharp forms.

## i. Overview

`maxInfluence_pbiased_corrected` needs only `0 < p < 1`; its constant involves the correction
`pBiasedCorrection p ≤ 1/16`. The sharp forms are conditional: `maxInfluence_pbiased_of_absorbed`
assumes the correction is absorbed (`hcorr`), `maxInfluence_pbiased_largeInfl` assumes a large
maximal influence, `maxInfluence_pbiased_of_hypercontractive` assumes `p`-biased hypercontractivity,
and `maxInfluence_qOne_compactWindow_of_bkkkl` assumes it on a window around `1/2`.

## ii. Key results

- `maxInfluence_pbiased_corrected`: corrected KKL bound, for `0 < p < 1` and every event.
- `maxInfluence_pbiased_of_hypercontractive`: sharp bound, conditional on hypercontractivity.
- `maxInfluence_qOne_compactWindow_of_bkkkl`: bound on `[ε, 1 - ε]`, conditional on `p`-biased
  hypercontractivity at `1 - ε/2`.

## iii. Table of contents

- A. Log-gain to maximal influence
- B. Corrected bound
- C. Conditional sharp bounds

## iv. References

* J. Kahn, G. Kalai, N. Linial, *The influence of variables on Boolean functions*, FOCS 1988.
* M. Talagrand, *On Russo's approximate zero-one law*, Ann. Probab. 22 (1994).
-/

@[expose] public section

open scoped BigOperators
open Finset Real Set

namespace StatMech.BeffaraDC

open StatMech ConfigSpace Probability OSSS TwoDim

variable {E : Type*} [Fintype E] [DecidableEq E]

/-! ## A. Log-gain to maximal influence -/

private lemma maxInfl_or_log_reciprocal_lower_bound [hE : Nonempty E]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (φ : ConfigSpace E → Bool) :
    let f : ConfigSpace E → ℝ := fun ω => if φ ω then 1 else 0
    let n : ℝ := Fintype.card E
    let δ := Probability.maxInfl (OSSS.bernoulliWeight p) f
    OSSS.var (OSSS.bernoulliWeight p) f * Real.log n / n ≤ δ ∨
      Real.log n / 2 ≤ Real.log (1 / δ) := by
  intro f n δ
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hs := Real.sqrt_pos.2 hn
  have hprob := OSSS.bernoulliWeight_isProbWeight (E := E) hp0.le hp1.le
  have hδ0 : 0 ≤ δ := Probability.kkl_maxInfl_nonneg hprob f
  rcases hδ0.eq_or_lt with hz | hδ
  · have hV : OSSS.var (OSSS.bernoulliWeight p) f = 0 :=
      (Probability.kkl_var_indicator_eq _ φ).trans
        (Probability.vgc_var_zero_of_maxInfl_zero hp0 hp1 φ hz.symm)
    exact Or.inl (by simpa only [hV, zero_mul, zero_div] using hδ0)
  rcases le_total (1 / Real.sqrt n) δ with hlarge | hsmall
  · left
    have hV4 : OSSS.var (OSSS.bernoulliWeight p) f ≤ 1 / 4 :=
      Probability.kkl_var_le_quarter _ φ
    have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg _
    have hVL : OSSS.var (OSSS.bernoulliWeight p) f * Real.log n ≤ Real.sqrt n := by
      calc
        _ ≤ (1 / 4 : ℝ) * Real.log n := mul_le_mul_of_nonneg_right hV4 hlog0
        _ ≤ Real.log n / 2 := by linarith
        _ = Real.log (Real.sqrt n) := (Real.log_sqrt hn.le).symm
        _ ≤ Real.sqrt n := Real.log_le_self hs.le
    rw [← Real.sqrt_div_self'] at hlarge
    exact (div_le_div_of_nonneg_right hVL hn.le).trans hlarge
  · right
    rw [← Real.log_sqrt hn.le]
    exact Real.log_le_log hs ((le_one_div hs hδ).2 hsmall)

lemma maxInfl_ge_scaled_var_mul_log_card_of_logGain [Nonempty E]
    {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    (φ : ConfigSpace E → Bool)
    (hgain : c * OSSS.var (OSSS.bernoulliWeight p)
          (fun ω => if φ ω then (1 : ℝ) else 0)
        * Real.log (1 / Probability.maxInfl (OSSS.bernoulliWeight p)
          (fun ω => if φ ω then (1 : ℝ) else 0))
      ≤ Probability.totalInfl (OSSS.bernoulliWeight p)
          (fun ω => if φ ω then (1 : ℝ) else 0)) :
    (c / 2) * OSSS.var (OSSS.bernoulliWeight p)
          (fun ω => if φ ω then (1 : ℝ) else 0)
        * Real.log (Fintype.card E : ℝ) / (Fintype.card E : ℝ)
      ≤ Probability.maxInfl (OSSS.bernoulliWeight p)
          (fun ω => if φ ω then (1 : ℝ) else 0) := by
  let f : ConfigSpace E → ℝ := fun ω => if φ ω then 1 else 0
  let n : ℝ := Fintype.card E
  let V : ℝ := OSSS.var (OSSS.bernoulliWeight p) f
  let δ : ℝ := Probability.maxInfl (OSSS.bernoulliWeight p) f
  change (c / 2) * V * Real.log n / n ≤ δ
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hprob := OSSS.bernoulliWeight_isProbWeight (E := E) hp0.le hp1.le
  have hV0 : 0 ≤ V := Probability.kkl_var_nonneg hprob f
  rcases maxInfl_or_log_reciprocal_lower_bound hp0 hp1 φ with hlarge | hlog_lower
  · have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg _
    have hscaled : (c / 2) * V * Real.log n ≤ V * Real.log n := by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg hV0 hlog0) (by linarith)
    exact (div_le_div_of_nonneg_right hscaled hn.le).trans hlarge
  · have hKKL : c * V * Real.log (1 / δ) ≤ n * δ :=
      hgain.trans (Probability.kkl_maxInfl_ge_avg _ f)
    have hVlog : (c / 2) * V * Real.log n ≤ c * V * Real.log (1 / δ) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hlog_lower (mul_nonneg hc0 hV0)
    exact (div_le_iff₀ hn).2 (by simpa [mul_comm] using hVlog.trans hKKL)

/-! ## B. Corrected bound -/

/-- The correction term `(1 - 4 p (1 - p)) σ_p ²` in the `p`-biased KKL bound, where
  `σ_p = √(p (1 - p))`. -/
noncomputable def pBiasedCorrection (p : ℝ) : ℝ :=
  (1 - 4 * p * (1 - p)) * (Probability.ptn_sigma p) ^ 2

lemma pBiasedCorrection_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ pBiasedCorrection p := by
  rw [pBiasedCorrection, Probability.ptn_sigma_sq hp0 hp1]
  exact mul_nonneg (by nlinarith [sq_nonneg (1 - 2 * p)]) (by nlinarith)

lemma pBiasedCorrection_le_one_sixteenth {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    pBiasedCorrection p ≤ 1 / 16 := by
  rw [pBiasedCorrection, Probability.ptn_sigma_sq hp0 hp1]
  nlinarith [sq_nonneg (p * (1 - p) - 1 / 8)]

lemma maxInfl_pbiased_corrected [Nonempty E]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (φ : ConfigSpace E → Bool) :
    OSSS.var (OSSS.bernoulliWeight p)
          (fun ω => if φ ω then (1 : ℝ) else 0)
        * Real.log (Fintype.card E : ℝ) / (Fintype.card E : ℝ)
        / (1 + pBiasedCorrection p * Real.log (Fintype.card E : ℝ))
      ≤ Probability.maxInfl (OSSS.bernoulliWeight p)
          (fun ω => if φ ω then (1 : ℝ) else 0) := by
  let f : ConfigSpace E → ℝ := fun ω => if φ ω then 1 else 0
  let n : ℝ := Fintype.card E
  let V : ℝ := OSSS.var (OSSS.bernoulliWeight p) f
  let δ : ℝ := Probability.maxInfl (OSSS.bernoulliWeight p) f
  let L : ℝ := Real.log (1 / δ)
  let a : ℝ := pBiasedCorrection p
  change V * Real.log n / n / (1 + a * Real.log n) ≤ δ
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hprob := OSSS.bernoulliWeight_isProbWeight (E := E) hp0.le hp1.le
  have hV0 : 0 ≤ V := Probability.kkl_var_nonneg hprob f
  have ha0 : 0 ≤ a := pBiasedCorrection_nonneg hp0 hp1
  have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have hden1 : 1 ≤ 1 + a * Real.log n :=
    le_add_of_nonneg_right (mul_nonneg ha0 hlog0)
  rcases maxInfl_or_log_reciprocal_lower_bound hp0 hp1 φ with hlarge | hlog_lower
  · have hnum0 : 0 ≤ V * Real.log n / n := div_nonneg (mul_nonneg hV0 hlog0) hn.le
    exact (div_le_self hnum0 hden1).trans hlarge
  have hdenpos : 0 < 1 + a * Real.log n := lt_of_lt_of_le zero_lt_one hden1
  have hL0 : 0 ≤ L := (div_nonneg hlog0 zero_le_two).trans hlog_lower
  have hCpos : 0 < 1 + 2 * a * L := by positivity
  have hratio : Real.log n / (1 + a * Real.log n) ≤ (2 * L) / (1 + 2 * a * L) := by
    apply (div_le_div_iff₀ hdenpos hCpos).2
    linarith only [show Real.log n / 2 ≤ L from hlog_lower]
  have hnear : 2 * V * L ≤
      (1 + 2 * a * L) * Probability.totalInfl (OSSS.bernoulliWeight p) f := by
    have h := Probability.nhb_nearHalf_kkl hp0 hp1 φ
    simpa only [V, δ, L, a, pBiasedCorrection, f, mul_assoc] using h
  rw [div_right_comm, div_le_iff₀ hn, mul_comm δ, mul_div_assoc]
  calc
    V * (Real.log n / (1 + a * Real.log n))
        ≤ V * ((2 * L) / (1 + 2 * a * L)) := mul_le_mul_of_nonneg_left hratio hV0
    _ = 2 * V * L / (1 + 2 * a * L) := by ring
    _ ≤ Probability.totalInfl (OSSS.bernoulliWeight p) f := by
      rw [div_le_iff₀ hCpos, mul_comm _ (1 + 2 * a * L)]
      exact hnear
    _ ≤ n * δ := Probability.kkl_maxInfl_ge_avg _ f

/-- Transfer from the indicator function to the event: let `E` be a nonempty finite type with
  decidable equality, `p` any real number, `A ⊆ {0, 1}^E` an event with decidable membership and
  indicator `1_A`, and `F : ℝ → ℝ`. If `F (Var 1_A) ≤ maxInfl 1_A`, with the variance and maximal
  influence computed with `OSSS.bernoulliWeight p`, then some coordinate `e` has
  `F (StatMech.prob p A * (1 - StatMech.prob p A)) ≤ influence p A e`. -/
private lemma exists_influence_ge_of_maxInfl_decide [Nonempty E] {p : ℝ}
    (A : Set (ConfigSpace E)) [DecidablePred (· ∈ A)] (F : ℝ → ℝ)
    (hmax : F (OSSS.var (OSSS.bernoulliWeight p)
          (fun ω => if decide (ω ∈ A) then (1 : ℝ) else 0))
      ≤ Probability.maxInfl (OSSS.bernoulliWeight p)
          (fun ω => if decide (ω ∈ A) then (1 : ℝ) else 0)) :
    ∃ e : E, F (StatMech.prob p A * (1 - StatMech.prob p A)) ≤ influence p A e := by
  rw [TwoDim.kklw_decide_eq_indicator A, TwoDim.kklw_var_eq] at hmax
  obtain ⟨e, he⟩ := Probability.kkl_exists_maxInfl
    (OSSS.bernoulliWeight p) (A.indicator (fun _ => (1 : ℝ)))
  refine ⟨e, ?_⟩
  rw [TwoDim.kklw_influence_eq_infl, he]
  exact hmax

/-- Corrected Kahn–Kalai–Linial bound: for a nonempty finite set `E`, `0 < p < 1` and every event
  `A ⊆ {0, 1}^E`, some coordinate `e` has influence (pivotal probability) at least
  `P_p(A) (1 - P_p(A)) log |E| / |E| / (1 + c_p log |E|)` under the `p`-biased product measure
  `P_p`, where `c_p = pBiasedCorrection p`. -/
lemma maxInfluence_pbiased_corrected [Nonempty E]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (A : Set (ConfigSpace E)) :
    ∃ e : E,
      StatMech.prob p A * (1 - StatMech.prob p A)
          * Real.log (Fintype.card E : ℝ) / (Fintype.card E : ℝ)
          / (1 + pBiasedCorrection p * Real.log (Fintype.card E : ℝ))
        ≤ influence p A e := by
  classical
  exact exists_influence_ge_of_maxInfl_decide A
    (fun v => v * Real.log (Fintype.card E : ℝ) / (Fintype.card E : ℝ)
      / (1 + pBiasedCorrection p * Real.log (Fintype.card E : ℝ)))
    (maxInfl_pbiased_corrected hp0 hp1 (fun ω => decide (ω ∈ A)))

lemma maxInfluence_qOne_compactWindow [Nonempty E]
    {ε p : ℝ} (hε0 : 0 < ε) (hp : p ∈ Set.Icc ε (1 - ε))
    (A : Set (ConfigSpace E)) :
    ∃ e : E,
      StatMech.prob p A * (1 - StatMech.prob p A)
          * Real.log (Fintype.card E : ℝ) / (Fintype.card E : ℝ)
          / (1 + pBiasedCorrection p * Real.log (Fintype.card E : ℝ))
        ≤ influence p A e := by
  have hp0 : 0 < p := lt_of_lt_of_le hε0 hp.1
  have hp1 : p < 1 := by linarith [hp.2, hε0]
  exact maxInfluence_pbiased_corrected hp0 hp1 A

/-! ## C. Conditional sharp bounds -/

lemma maxInfluence_pbiased_of_absorbed [Nonempty E]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (A : Set (ConfigSpace E))
    (hcorr : 2 * (1 - 4 * p * (1 - p)) * (Probability.ptn_sigma p) ^ 2
        * Real.log (1 / Probability.maxInfl (OSSS.bernoulliWeight p)
          (A.indicator (fun _ => (1 : ℝ)))) ≤ 1) :
    ∃ e : E,
      (1 / 2 : ℝ) * (StatMech.prob p A * (1 - StatMech.prob p A))
          * Real.log (Fintype.card E : ℝ) / (Fintype.card E : ℝ)
        ≤ influence p A e := by
  classical
  let φ : ConfigSpace E → Bool := fun ω => decide (ω ∈ A)
  rw [← TwoDim.kklw_decide_eq_indicator A] at hcorr
  have hgain := Probability.nhb_nearHalf_kkl_absorbed hp0 hp1 φ hcorr
  have hmax := maxInfl_ge_scaled_var_mul_log_card_of_logGain
    (E := E) hp0 hp1 (c := 1) (by norm_num) (by norm_num) φ (by
      simpa using hgain)
  exact exists_influence_ge_of_maxInfl_decide A
    (fun v => (1 / 2 : ℝ) * v * Real.log (Fintype.card E : ℝ) / (Fintype.card E : ℝ)) hmax

lemma maxInfluence_pbiased_largeInfl
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (A : Set (ConfigSpace E))
    (hlarge : Real.exp (-(1 / (2 * (p * (1 - p)))))
      ≤ Probability.maxInfl (OSSS.bernoulliWeight p)
          (A.indicator (fun _ => (1 : ℝ)))) :
    ∃ e : E,
      StatMech.prob p A * (1 - StatMech.prob p A)
          * Real.log (Fintype.card E : ℝ) / (Fintype.card E : ℝ)
        ≤ influence p A e := by
  classical
  let φ : ConfigSpace E → Bool := fun ω => decide (ω ∈ A)
  rw [← TwoDim.kklw_decide_eq_indicator A] at hlarge
  have hgain := Probability.pkc_kkl_logGain_largeInfl hp0 hp1 φ hlarge
  have hmax := maxInfl_ge_scaled_var_mul_log_card_of_logGain
    (E := E) hp0 hp1 (c := 2) (by norm_num) (by norm_num) φ hgain
  exact exists_influence_ge_of_maxInfl_decide A
    (fun v => v * Real.log (Fintype.card E : ℝ) / (Fintype.card E : ℝ))
    (by simpa [φ] using hmax)

lemma maxInfluence_pbiased_of_hypercontractive
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (H : Probability.KKLHypercontractive p 2) (A : Set (ConfigSpace E)) :
    ∃ e : E,
      StatMech.prob p A * (1 - StatMech.prob p A)
          * Real.log (Fintype.card E : ℝ) / (Fintype.card E : ℝ)
        ≤ influence p A e := by
  classical
  let φ : ConfigSpace E → Bool := fun ω => decide (ω ∈ A)
  have hgain : 2 * OSSS.var (OSSS.bernoulliWeight p)
        (fun ω => if φ ω then (1 : ℝ) else 0)
      * Real.log (1 / Probability.maxInfl (OSSS.bernoulliWeight p)
        (fun ω => if φ ω then (1 : ℝ) else 0))
      ≤ Probability.totalInfl (OSSS.bernoulliWeight p)
          (fun ω => if φ ω then (1 : ℝ) else 0) := H φ
  have hmax := maxInfl_ge_scaled_var_mul_log_card_of_logGain
    (E := E) hp0 hp1 (c := 2) (by norm_num) (by norm_num) φ hgain
  exact exists_influence_ge_of_maxInfl_decide A
    (fun v => v * Real.log (Fintype.card E : ℝ) / (Fintype.card E : ℝ))
    (by simpa [φ] using hmax)

lemma maxInfluence_qOne_compactWindow_of_bkkkl
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    {ε p : ℝ} (hε0 : 0 < ε) (hp : p ∈ Set.Icc ε (1 - ε))
    (Hpb : Probability.kpb_PBiasedHC (1 - ε / 2))
    (A : Set (ConfigSpace E)) :
    ∃ e : E,
      StatMech.prob p A * (1 - StatMech.prob p A)
          * Real.log (Fintype.card E : ℝ) / (Fintype.card E : ℝ)
        ≤ influence p A e := by
  have hp0 : 0 < p := lt_of_lt_of_le hε0 hp.1
  have hp1 : p < 1 := by linarith [hp.2, hε0]
  have H : Probability.KKLHypercontractive p 2 := by
    intro E' _ _ _ φ
    rcases lt_trichotomy p (1 / 2 : ℝ) with hbelow | hmid | habove
    · have href : Probability.KKLHypercontractive (1 - p) 2 := by
        apply Hpb (1 - p)
        constructor
        · linarith
        · linarith [hp.1]
      have hreflected : Probability.KKLHypercontractive (1 - (1 - p)) 2 :=
        Probability.kpb_kkl_reflect (p := 1 - p) href
      have hr := hreflected (E := E') φ
      simpa only [sub_sub_cancel] using hr
    · subst p
      exact Probability.fsr_pbiased_endpoint (E := E') φ
    · have hpwindow : p ∈ Set.Ioo (1 / 2 : ℝ) (1 - ε / 2) := by
        constructor
        · exact habove
        · linarith [hp.2]
      exact Hpb p hpwindow φ
  exact maxInfluence_pbiased_of_hypercontractive hp0 hp1 H A

end StatMech.BeffaraDC
