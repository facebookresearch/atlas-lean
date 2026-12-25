/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Epidemiology.VaccinationEffortOptimality
import Batteries.Tactic.Lint
import Mathlib.Tactic.Linarith

/-! # Sanity checks and axiom audit for Theorems 1–3 of maximal-effort vaccination -/

open Domains.Biology.Epidemiology.VaccinationEffort MeasureTheory Set
open Domains.Biology.Epidemiology.VaccinationPriority (doses)
open WantedExt.Biology.Epidemiology.VaccinationEffortWanted

namespace DomainsTest.Biology.Epidemiology.VaccinationEffortOptimality

noncomputable section

private def zeroModel : Model Unit where
  size _ := 1
  initialS _ := 1
  initialI _ := 0
  betaUU _ _ := 0
  betaUV _ _ := 0
  betaVU _ _ := 0
  betaVV _ _ := 0
  muU _ := 1
  muV _ := 1

private theorem zeroModel_valid : zeroModel.Valid := by
  constructor <;> simp [zeroModel]

private def baseline : Program Unit where
  rate _ _ := 0
  path _ _ := ⟨1, 0, 0, 0, 0, 0⟩
  removed _ := 0
  removedV _ := 0
  finalDoses _ := 0

private theorem zeroModel_solves_zero_removals {u : Unit → ℝ → ℝ} {x : ℝ → Unit → Mass}
    (hx : zeroModel.Solves u x) : ∀ t ≥ 0, (x t ()).r = 0 ∧ (x t ()).rv = 0 := by
  obtain ⟨hn, _, hi, hr, _, hj, hz⟩ := hx ()
  have hi0 (r : ℝ) (hr₀ : 0 ≤ r) : (x r ()).i = 0 := by
    have eq := (hi r hr₀).2
    simp [zeroModel] at eq
    have hneg : -(∫ s in (0 : ℝ)..r, (x s ()).i) ≤ 0 := by
      rw [neg_nonpos]
      exact intervalIntegral.integral_nonneg hr₀ fun s h => (hn s h.1).2.1
    exact le_antisymm (eq.trans_le hneg) (hn r hr₀).2.1
  have hj0 (r : ℝ) (hr₀ : 0 ≤ r) : (x r ()).iv = 0 := by
    have eq := (hj r hr₀).2
    simp [zeroModel] at eq
    have hneg : -(∫ s in (0 : ℝ)..r, (x s ()).iv) ≤ 0 := by
      rw [neg_nonpos]
      exact intervalIntegral.integral_nonneg hr₀ fun s h => (hn s h.1).2.2.2.2.1
    exact le_antisymm (eq.trans_le hneg) (hn r hr₀).2.2.2.2.1
  have vanish (f : ℝ → ℝ) (hf : ∀ r ≥ 0, f r = 0) (t : ℝ) (ht : 0 ≤ t) :
      (∫ s in (0 : ℝ)..t, f s) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun r h => hf r (by
      rw [uIcc_of_le ht] at h; exact h.1)), intervalIntegral.integral_zero]
  intro t ht
  have hr' := (hr t ht).2
  have hz' := (hz t ht).2
  simp [zeroModel, vanish _ hi0 t ht] at hr'
  simp [zeroModel, vanish _ hj0 t ht] at hz'
  exact ⟨hr', hz'⟩

private theorem baseline_unique (x : ℝ → Unit → Mass) (hx : zeroModel.Solves baseline.rate x) :
    EqOn x baseline.path (Ici 0) := by
  rintro t ht
  funext g
  obtain ⟨hr', hz'⟩ := zeroModel_solves_zero_removals hx t ht
  obtain ⟨hn, hs, hi, _, hv, hj, _⟩ := hx g
  have hi0 (r : ℝ) (hr₀ : 0 ≤ r) : (x r g).i = 0 := by
    have eq := (hi r hr₀).2
    simp [zeroModel] at eq
    have hneg : -(∫ s in (0 : ℝ)..r, (x s g).i) ≤ 0 := by
      rw [neg_nonpos]
      exact intervalIntegral.integral_nonneg hr₀ fun s h => (hn s h.1).2.1
    exact le_antisymm (eq.trans_le hneg) (hn r hr₀).2.1
  have hj0 (r : ℝ) (hr₀ : 0 ≤ r) : (x r g).iv = 0 := by
    have eq := (hj r hr₀).2
    simp [zeroModel] at eq
    have hneg : -(∫ s in (0 : ℝ)..r, (x s g).iv) ≤ 0 := by
      rw [neg_nonpos]
      exact intervalIntegral.integral_nonneg hr₀ fun s h => (hn s h.1).2.2.2.2.1
    exact le_antisymm (eq.trans_le hneg) (hn r hr₀).2.2.2.2.1
  have hs' := (hs t ht).2
  have hv' := (hv t ht).2
  simp [zeroModel, baseline, susceptibleDoses, doses] at hs' hv'
  have hi' := hi0 t ht
  have hj' := hj0 t ht
  cases hxt : x t g
  simp_all [baseline]

private theorem baseline_feasible (B : ℝ → ℝ) (hB : ∀ t ≥ 0, 0 ≤ B t) :
    Feasible zeroModel (fun _ => 1) B baseline := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, baseline_unique, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro g; simp [baseline]
  · intro g; exact ⟨0, fun t => (abs_zero (α := ℝ)).le⟩
  · intro g t _; exact le_rfl
  · intro g t _; simp [baseline, zeroModel, doses]
  · simp [Model.Solves, Balance, Mass.Nonnegative, baseline, zeroModel, susceptibleDoses, doses]
  · intro g; exact tendsto_const_nhds
  · intro g; exact tendsto_const_nhds
  · intro g
    change Filter.Tendsto (fun t : ℝ => ∫ _ in (0 : ℝ)..t, (0 : ℝ)) Filter.atTop (nhds 0)
    simpa only [intervalIntegral.integral_zero] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0 : ℝ)) Filter.atTop (nhds 0))
  · intro g t _; exact intervalIntegrable_const
  · intro g t _; exact le_rfl
  · intro t _; simp [baseline]
  · intro t ht; simp [baseline, doses, hB t ht]
  · intro g t _; simp [baseline, zeroModel, doses]

private theorem zeroModel_burden_eq_zero (w : Weights Unit) {V : Program Unit}
    (hV : Admissible zeroModel V) : burden w V = 0 := by
  have hrem := zeroModel_solves_zero_removals hV.solves
  have h1 : Filter.Tendsto (fun t => (V.path t ()).r) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0 : ℝ)) Filter.atTop (nhds 0)).congr'
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hrem t ht).1.symm)
  have h2 : Filter.Tendsto (fun t => (V.path t ()).rv) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0 : ℝ)) Filter.atTop (nhds 0)).congr'
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hrem t ht).2.symm)
  have hr : V.removed () = 0 := tendsto_nhds_unique (hV.limitU ()) h1
  have hrv : V.removedV () = 0 := tendsto_nhds_unique (hV.limitV ()) h2
  simp [burden, hr, hrv]

private def stockRate (b t : ℝ) : ℝ := if t < b then 1 else 0

private theorem stockRate_anti (b : ℝ) : Antitone (stockRate b) := by
  intro s t hst
  by_cases h : t < b
  · simp [stockRate, h, hst.trans_lt h]
  · simp only [stockRate, ite_eq_right h]
    split <;> norm_num

private theorem stockRate_before {b t : ℝ} (ht : 0 ≤ t) (htb : t ≤ b) :
    doses (stockRate b) t = t := by
  unfold doses
  rw [intervalIntegral.integral_congr_Ioo_of_le (f := stockRate b) (g := fun _ => (1 : ℝ)) ht
    (fun _ hs => ite_eq_left (hs.2.trans_le htb))]
  simp

private theorem stockRate_doses {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    doses (stockRate b) t = min t b := by
  rcases le_total t b with h | h
  · rw [min_eq_left h]; exact stockRate_before ht h
  · rw [min_eq_right h]
    have h₁ := stockRate_before (b := b) hb le_rfl
    have h₂ : (∫ s in b..t, stockRate b s) = 0 := by
      rw [intervalIntegral.integral_congr_Ioo_of_le (f := stockRate b) (g := fun _ => (0 : ℝ)) h
        (fun _ hs => ite_eq_right (not_lt.mpr hs.1.le)), intervalIntegral.integral_zero]
    unfold doses at h₁ ⊢
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := b)
      (stockRate_anti b).intervalIntegrable (stockRate_anti b).intervalIntegrable, h₁, h₂, add_zero]

private theorem flatStock_effort (b : ℝ) (hb : 0 ≤ b) :
    Effort (fun _ => 1) (fun _ => b) (stockRate b) := by
  refine ⟨fun _ _ => zero_le_one, fun _ _ => hb, monotoneOn_const, differentiableOn_const b,
    fun _ _ => (stockRate_anti b).intervalIntegrable, ⟨1, ?_⟩, ?_⟩
  · intro t _; unfold stockRate; split <;> norm_num
  · intro t ht
    have hd : derivWithin (fun _ : ℝ => b) (Ici 0) t = 0 := by simp
    rw [stockRate_doses hb ht, hd]
    by_cases h : t < b
    · simp [stockRate, h, min_eq_left h.le]
    · simp [stockRate, h, min_eq_right (le_of_not_gt h)]

private theorem stockRate_ae_continuousWithinAt (b : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ContinuousWithinAt (stockRate b) (Ici 0) t := by
  have hne : ∀ᵐ t : ℝ, t ≠ b := by rw [ae_iff]; simp
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [hne] with t hne _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (continuousAt_const.congr_of_eventuallyEq
      ((eventually_lt_nhds hlt).mono fun _ hs => ite_eq_left hs)).continuousWithinAt
  · exact (continuousAt_const.congr_of_eventuallyEq
      ((eventually_gt_nhds hgt).mono fun _ hs => ite_eq_right hs.not_gt)).continuousWithinAt

/-- Non-vacuity test for Theorem 2 (`exists_optimal_fullEffort`) with both a supply cap below 1
(`b = 1/2`) and a supply cap above 1 (`b = 2`), verifying cumulative doses, pointwise rate, and
weakly lower burden via Theorem 1 (`burden_le_of_dominates`). -/
theorem witness_fullEffort_stock_caps (w : Weights Unit) :
    (∃ Q, Optimal zeroModel (fun _ => 1) (fun _ => 1 / 2) (burden w) Q ∧
      (∀ t ≥ 0, Q.rate () t = if t < 1 / 2 then 1 else 0) ∧
      (∀ t ≥ 0, doses (Q.rate ()) t = min t (1 / 2)) ∧
      burden w Q ≤ burden w baseline) ∧
    (∃ Q, Optimal zeroModel (fun _ => 1) (fun _ => 2) (burden w) Q ∧
      (∀ t ≥ 0, doses (Q.rate ()) t = min t 1) ∧
      (∀ t ≥ 0, Q.rate () t = if t < 1 then 1 else 0)) := by
  have hopt12 : Optimal zeroModel (fun _ => 1) (fun _ => 1 / 2) (burden w) baseline := by
    refine ⟨baseline_feasible (fun _ => 1 / 2) (fun _ _ => by norm_num),
      isMinOn_iff.mpr fun V hV => ?_⟩
    rw [zeroModel_burden_eq_zero w
        (baseline_feasible (fun _ => 1 / 2) (fun _ _ => by norm_num)).toAdmissible,
      zeroModel_burden_eq_zero w hV.toAdmissible]
  obtain ⟨⟨Q₁, hQ₁_opt, hQ₁_doses⟩, hQ₁_cont⟩ :=
    exists_optimal_fullEffort zeroModel zeroModel_valid w
      (fun _ => 1) (fun _ => 1 / 2) (stockRate (1 / 2))
      (flatStock_effort (1 / 2) (by norm_num)) ⟨baseline, hopt12⟩
  have hQ₁_sum : ∀ t ≥ 0, doses (Q₁.rate ()) t = min t (1 / 2) := fun t ht => by
    have hd := hQ₁_doses t ht
    rwa [Fintype.sum_unique, stockRate_doses (by norm_num) ht,
      min_eq_left ((min_le_right t (1 / 2)).trans (by norm_num))] at hd
  obtain ⟨Q₁', hQ₁'_opt, hQ₁'_rate⟩ := hQ₁_cont (stockRate_ae_continuousWithinAt (1 / 2))
  have hdom : Dominates Q₁' Q₁ := fun g t ht => by
    rw [Unique.eq_default g]
    rw [hQ₁_sum t ht]
    have hbal : ∀ s ≥ 0, Q₁'.rate () s = stockRate (1 / 2) s := fun s hs => by
      have hr := hQ₁'_rate s hs
      rw [Fintype.sum_unique, stockRate_doses (by norm_num) hs] at hr
      rwa [ite_eq_left ((min_le_right s (1 / 2)).trans_lt (by norm_num))] at hr
    have heq : doses (Q₁'.rate ()) t = doses (stockRate (1 / 2)) t := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      exact hbal s hs.1
    rw [heq, stockRate_doses (by norm_num) ht]
  have hburd := burden_le_of_dominates zeroModel zeroModel_valid w Q₁ Q₁'
    hQ₁_opt.1.toAdmissible hQ₁'_opt.1.toAdmissible hdom
  have hQ₁'_pt : ∀ t ≥ 0, Q₁'.rate () t = if t < 1 / 2 then 1 else 0 := fun t ht => by
    have hr := hQ₁'_rate t ht
    rw [Fintype.sum_unique, stockRate_doses (by norm_num) ht] at hr
    rwa [ite_eq_left ((min_le_right t (1 / 2)).trans_lt (by norm_num))] at hr
  have hQ₁'_doses : ∀ t ≥ 0, doses (Q₁'.rate ()) t = min t (1 / 2) := fun t ht => by
    have heq : doses (Q₁'.rate ()) t = doses (stockRate (1 / 2)) t := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      exact hQ₁'_pt s hs.1
    rw [heq, stockRate_doses (by norm_num) ht]
  have hopt2 : Optimal zeroModel (fun _ => 1) (fun _ => 2) (burden w) baseline := by
    refine ⟨baseline_feasible (fun _ => 2) (fun _ _ => by norm_num),
      isMinOn_iff.mpr fun V hV => ?_⟩
    rw [zeroModel_burden_eq_zero w
        (baseline_feasible (fun _ => 2) (fun _ _ => by norm_num)).toAdmissible,
      zeroModel_burden_eq_zero w hV.toAdmissible]
  obtain ⟨⟨_, _⟩, hQ₂_cont⟩ :=
    exists_optimal_fullEffort zeroModel zeroModel_valid w
      (fun _ => 1) (fun _ => 2) (stockRate 2)
      (flatStock_effort 2 (by norm_num)) ⟨baseline, hopt2⟩
  obtain ⟨Q₂, hQ₂_opt, hQ₂_rate⟩ := hQ₂_cont (stockRate_ae_continuousWithinAt 2)
  refine ⟨⟨Q₁', hQ₁'_opt, hQ₁'_pt, hQ₁'_doses,
      hburd.trans (isMinOn_iff.mp hQ₁_opt.2 baseline
        (baseline_feasible (fun _ => 1 / 2) (fun _ _ => by norm_num)))⟩,
    ⟨Q₂, hQ₂_opt, ?_, ?_⟩⟩
  · intro t ht
    have heq : doses (Q₂.rate ()) t = doses (stockRate 1) t := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      have hr := hQ₂_rate s hs.1
      rw [Fintype.sum_unique, stockRate_doses (by norm_num) hs.1] at hr
      rw [hr]
      by_cases h1 : s < 1
      · simp [stockRate, h1, show s < 2 by linarith]
      · simp [stockRate, h1]
    rw [heq, stockRate_doses zero_le_one ht]
  · intro t ht
    have hr := hQ₂_rate t ht
    rw [Fintype.sum_unique, stockRate_doses (by norm_num) ht] at hr
    rw [hr]
    by_cases h1 : t < 1
    · simp [stockRate, h1, show t < 2 by linarith]
    · simp [h1]

/-- Non-vacuity test for Theorem 3 (`exists_optimal_stoppedEffort`): when terminal cost penalizes
first doses, the stopped maximal-effort optimizer preserves `finalDoses = 0` and has zero rate
and zero cumulative doses everywhere while remaining optimal. -/
theorem witness_stoppedEffort_zero_target (w : Weights Unit) :
    let F : (Unit → ℝ) → ℝ := fun d => |d ()|
    let J := fun V : Program Unit => burden w V + F V.finalDoses
    ∃ Q, Optimal zeroModel (fun _ => 1) (fun _ => 2) J Q ∧
      Q.finalDoses = baseline.finalDoses ∧
      (∀ t ≥ 0, doses (Q.rate ()) t = 0) ∧
      (∀ t ≥ 0, Q.rate () t = 0) := by
  intro F J
  have hfeas : Feasible zeroModel (fun _ => 1) (fun _ => 2) baseline :=
    baseline_feasible (fun _ => 2) (fun _ _ => by norm_num)
  have hopt : Optimal zeroModel (fun _ => 1) (fun _ => 2) J baseline := by
    refine ⟨hfeas, isMinOn_iff.mpr fun V hV => ?_⟩
    change burden w baseline + |baseline.finalDoses ()| ≤ burden w V + |V.finalDoses ()|
    rw [zeroModel_burden_eq_zero w hfeas.toAdmissible,
      zeroModel_burden_eq_zero w hV.toAdmissible]
    simp [baseline, abs_nonneg]
  obtain ⟨⟨_, _⟩, hQ_cont⟩ :=
    exists_optimal_stoppedEffort zeroModel zeroModel_valid w F
      (fun _ => 1) (fun _ => 2) (stockRate 2) (flatStock_effort 2 (by norm_num)) baseline hopt
  obtain ⟨Q, hQ_opt, hQ_eq, hQ_rate⟩ := hQ_cont (stockRate_ae_continuousWithinAt 2)
  have htar : (∑ g, baseline.finalDoses g) = 0 := by simp [baseline]
  have hrate0 : ∀ t ≥ 0, Q.rate () t = 0 := fun t ht => by
    have hr := hQ_rate t ht
    rw [Fintype.sum_unique, htar, stockRate_doses (by norm_num) ht] at hr
    have hnn : 0 ≤ min t 2 := le_min ht (by norm_num)
    simpa [not_lt.mpr hnn] using hr
  refine ⟨Q, hQ_opt, hQ_eq, fun t ht => ?_, hrate0⟩
  unfold doses
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
    rw [uIcc_of_le ht] at hs; exact hrate0 s hs.1, intervalIntegral.integral_zero]

end

#print axioms witness_fullEffort_stock_caps
#print axioms witness_stoppedEffort_zero_target

end DomainsTest.Biology.Epidemiology.VaccinationEffortOptimality

#print axioms WantedExt.Biology.Epidemiology.VaccinationEffortWanted.burden_le_of_dominates
#print axioms WantedExt.Biology.Epidemiology.VaccinationEffortWanted.exists_optimal_fullEffort
#print axioms WantedExt.Biology.Epidemiology.VaccinationEffortWanted.exists_optimal_stoppedEffort

#lint only unusedArguments in Domains.Biology.Epidemiology.VaccinationEffortOptimality
#lint only unusedArguments in DomainsTest.Biology.Epidemiology.VaccinationEffortOptimality
