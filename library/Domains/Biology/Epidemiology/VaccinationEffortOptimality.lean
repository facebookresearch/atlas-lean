/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.VaccinationEffort
import MathlibExt.Analysis.ODE.CaratheodoryLinearSystem
import MathlibExt.Analysis.ODE.GronwallIntegral
import MathlibExt.Analysis.ODE.IntegralEquationComparison
import MathlibExt.Analysis.ODE.PicardIteration
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Optimality of maximal-effort vaccination

This module proves the formalized counterparts (in
`Domains.Biology.Epidemiology.VaccinationEffort`) of Theorems 1–3 of M. J. Penn and
C. A. Donnelly, *Optimality of Maximal-Effort Vaccination*, Bulletin of Mathematical Biology 85
(2023), doi:10.1007/s11538-023-01179-8.

Unlike the paper's unstated regularity conventions, the formalized results assume a valid
finite-group model (`Model.Valid`: group sizes summing to `1`, nonnegative initial masses
summing to group size, locally effective transmission rates
`0 ≤ betaVV ≤ betaUV, betaVU ≤ betaUU`, and `0 < muU ≤ muV` with integral balance laws
`Model.Solves`), nonnegative group weights with `[0, 1]` severity multipliers (`Weights`),
and, for Theorems 2–3, a maximal-effort rule `Effort A B χ` (with `A, B` nonnegative on
`[0, ∞)`, `B` nondecreasing and `[0, ∞)`-differentiable, `χ` bounded and locally integrable,
and `χ(t) = A(t)` if `∫₀ᵗ χ < B(t)` else `min(A(t), derivWithin B (Ici 0) t)`):

1. `burden_le_of_dominates` (Theorem 1): if `P, Q` are `Admissible` (class `C`: integrable,
   bounded, nonnegative rates with group-size dose caps and unique `m.Solves` paths with terminal
   limits, without aggregate capacity/supply constraints) and `Dominates Q P`
   ($\int_0^t P.\mathrm{rate}\,g \le \int_0^t Q.\mathrm{rate}\,g$ for all $g$ and $t \ge 0$), then
   $\mathrm{burden}\,w\,Q \le \mathrm{burden}\,w\,P$.
2. `exists_optimal_fullEffort` (Theorem 2): assuming a feasible minimizer of `burden w` exists
   (`∃ P, Optimal m A B (burden w) P`, rather than proving existence), there is an optimal program
   `Q` with cumulative total effort $\sum_g \int_0^t Q.\mathrm{rate}\,g = \min(\int_0^t \chi, 1)$
   for all $t \ge 0$; furthermore, under the additional hypothesis that `χ` is almost everywhere
   continuous within `[0, ∞)`, there is an optimal program whose pointwise total rate at every
   $t \ge 0$ equals $\chi(t)$ for $\int_0^t \chi < 1$ and $0$ for $\int_0^t \chi \ge 1$.
3. `exists_optimal_stoppedEffort` (Theorem 3): starting from a given feasible minimizer `P` of
   `J(V) = burden w V + F V.finalDoses` (`Optimal m A B J P`, rather than asserting that a
   minimizer exists for an arbitrary `F`), there is an optimal program `Q` of `J` with
   `Q.finalDoses = P.finalDoses` and cumulative total effort
   $\sum_g \int_0^t Q.\mathrm{rate}\,g = \min(\int_0^t \chi, \sum_g P.\mathrm{finalDoses}\,g)$
   for all $t \ge 0$, and again under almost-everywhere continuity of `χ` within `[0, ∞)`, an
   optimal program with the same terminal vector and the pointwise cutoff rate.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.VaccinationEffortWanted

open Domains.Biology.Epidemiology.VaccinationEffort MeasureTheory Set Filter
open Domains.Biology.Epidemiology.VaccinationPriority (doses)
open scoped Topology NNReal

variable {ι : Type*} [Fintype ι]

/-! ### Section 1: Analytic properties and closed-form representation of solutions -/

section SolutionStructure

private lemma model_size_nonneg {m : Model ι} (hm : m.Valid) (g : ι) : 0 ≤ m.size g := by
  have ⟨hS, hI, hsum⟩ := hm.initial g
  linarith

private lemma model_size_le_one {m : Model ι} (hm : m.Valid) (g : ι) : m.size g ≤ 1 := by
  have hle : m.size g ≤ ∑ j : ι, m.size j :=
    Finset.single_le_sum (fun j _ => model_size_nonneg hm j) (Finset.mem_univ g)
  linarith [hm.normalized]

private lemma balance_continuousOn {x f : ℝ → ℝ} {a T : ℝ} (hT : 0 ≤ T)
    (hb : Balance x f a) : ContinuousOn x (Icc 0 T) := by
  have hint := (hb T hT).1
  have hc : ContinuousOn (fun t => a + ∫ s in (0 : ℝ)..t, f s) (Icc 0 T) := by
    refine continuousOn_const.add ?_
    simpa only [uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  exact hc.congr fun t ht => (hb t ht.1).2

private lemma balance_sub {x f : ℝ → ℝ} {a s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hb : Balance x f a) : x t - x s = ∫ r in s..t, f r := by
  rw [(hb t ht).2, (hb s hs).2]
  have h1 := (hb s hs).1
  have h2 := (hb t ht).1
  have hst : IntervalIntegrable f volume s t := h1.symm.trans h2
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 hst
  linarith

private lemma balance_lipschitzOn {x f : ℝ → ℝ} {a T M : ℝ} (_hT : 0 ≤ T) (hM : 0 ≤ M)
    (hb : Balance x f a) (hbd : ∀ t ∈ Icc 0 T, |f t| ≤ M) :
    LipschitzOnWith M.toNNReal x (Icc 0 T) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro t₁ ht₁ t₂ ht₂
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal M hM, balance_sub ht₂.1 ht₁.1 hb]
  have hbd' := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (f := f) (a := t₂)
    (b := t₁) fun s hs => by
      have hs' : s ∈ Icc 0 T := (uIcc_subset_Icc ht₂ ht₁) (uIoc_subset_uIcc hs)
      simpa only [Real.norm_eq_abs] using hbd s hs'
  simpa only [Real.norm_eq_abs] using hbd'

private lemma balance_ac {x f : ℝ → ℝ} {a T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hb : Balance x f a) (hbd : ∀ t ∈ Icc 0 T, |f t| ≤ M) :
    AbsolutelyContinuousOnInterval x 0 T := by
  have hlip : LipschitzOnWith M.toNNReal x (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact balance_lipschitzOn hT hM hb hbd
  exact hlip.absolutelyContinuousOnInterval

private lemma balance_ae_hasDerivAt {x f : ℝ → ℝ} {a T : ℝ} (hT : 0 ≤ T)
    (hb : Balance x f a) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt x (f t) t := by
  have hint : IntervalIntegrable f volume 0 T := (hb T hT).1
  have hae := hint.ae_hasDerivAt_integral
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae] with t ht hmem
  have hmem' : t ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨hmem.1.le, hmem.2.le⟩
  have hd : HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, f r) (f t) t := ht hmem' 0 left_mem_uIcc
  have hev : x =ᶠ[𝓝 t] fun s => a + ∫ r in (0 : ℝ)..s, f r := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
    exact (hb s hs.1.le).2
  exact (hd.const_add a).congr_of_eventuallyEq hev

private lemma balance_monotoneOn_of_nonneg {x f : ℝ → ℝ} {a : ℝ}
    (hb : Balance x f a) (hf : ∀ t ≥ 0, 0 ≤ f t) : MonotoneOn x (Ici 0) := by
  intro s hs t ht hst
  have hsub := balance_sub hs ht hb
  have hnonneg : 0 ≤ ∫ r in s..t, f r :=
    intervalIntegral.integral_nonneg hst fun r hr => hf r (hs.trans hr.1)
  linarith

private lemma balance_antitoneOn_of_nonpos {x f : ℝ → ℝ} {a : ℝ}
    (hb : Balance x f a) (hf : ∀ t ≥ 0, f t ≤ 0) : AntitoneOn x (Ici 0) := by
  intro s hs t ht hst
  have hsub := balance_sub hs ht hb
  have hnonpos : ∫ r in s..t, f r ≤ 0 := by
    have hnn : 0 ≤ ∫ r in s..t, -f r :=
      intervalIntegral.integral_nonneg hst fun r hr => neg_nonneg.mpr (hf r (hs.trans hr.1))
    rw [intervalIntegral.integral_neg] at hnn
    linarith
  linarith

private lemma doses_balance {u : ℝ → ℝ} (hu : ∀ t ≥ 0, IntervalIntegrable u volume 0 t) :
    Balance (doses u) u 0 :=
  fun t ht => ⟨hu t ht, by simp [doses]⟩

private lemma doses_mono {u : ℝ → ℝ} (hu : ∀ t ≥ 0, IntervalIntegrable u volume 0 t)
    (hnn : ∀ t ≥ 0, 0 ≤ u t) : MonotoneOn (doses u) (Ici 0) :=
  balance_monotoneOn_of_nonneg (doses_balance hu) hnn

private lemma doses_nonneg {u : ℝ → ℝ} (hnn : ∀ t ≥ 0, 0 ≤ u t)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ doses u t :=
  intervalIntegral.integral_nonneg ht fun s hs => hnn s hs.1

private lemma doses_continuousOn {u : ℝ → ℝ}
    (hu : ∀ t ≥ 0, IntervalIntegrable u volume 0 t)
    {T : ℝ} (hT : 0 ≤ T) : ContinuousOn (doses u) (Icc 0 T) :=
  balance_continuousOn hT (doses_balance hu)

private lemma mass_total_eq_size {m : Model ι} (hm : m.Valid) {u : ι → ℝ → ℝ}
    {x : ℝ → ι → Mass} (hx : m.Solves u x) (g : ι) {t : ℝ} (ht : 0 ≤ t) :
    (x t g).s + (x t g).i + (x t g).r + (x t g).sv + (x t g).iv + (x t g).rv = m.size g := by
  obtain ⟨_, hs, hi, hr, hsv, hiv, hrv⟩ := hx g
  obtain ⟨ha_s, heq_s⟩ := hs t ht
  obtain ⟨ha_i, heq_i⟩ := hi t ht
  obtain ⟨ha_r, heq_r⟩ := hr t ht
  obtain ⟨ha_sv, heq_sv⟩ := hsv t ht
  obtain ⟨ha_iv, heq_iv⟩ := hiv t ht
  obtain ⟨ha_rv, heq_rv⟩ := hrv t ht
  dsimp only at heq_s heq_i heq_r heq_sv heq_iv heq_rv
  rw [heq_s, heq_i, heq_r, heq_sv, heq_iv, heq_rv]
  have hsum_int :
      (∫ s in (0 : ℝ)..t,
          -((∑ j, (m.betaUU g j * (x s j).i + m.betaUV g j * (x s j).iv)) * (x s g).s) -
            susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s)) +
      (∫ s in (0 : ℝ)..t,
          (∑ j, (m.betaUU g j * (x s j).i + m.betaUV g j * (x s j).iv)) * (x s g).s -
            m.muU g * (x s g).i) +
      (∫ s in (0 : ℝ)..t, m.muU g * (x s g).i) +
      (∫ s in (0 : ℝ)..t,
          -((∑ j, (m.betaVU g j * (x s j).i + m.betaVV g j * (x s j).iv)) * (x s g).sv) +
            susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s)) +
      (∫ s in (0 : ℝ)..t,
          (∑ j, (m.betaVU g j * (x s j).i + m.betaVV g j * (x s j).iv)) * (x s g).sv -
            m.muV g * (x s g).iv) +
      (∫ s in (0 : ℝ)..t, m.muV g * (x s g).iv) = 0 := by
    rw [← intervalIntegral.integral_add ha_s ha_i,
      ← intervalIntegral.integral_add (ha_s.add ha_i) ha_r,
      ← intervalIntegral.integral_add ((ha_s.add ha_i).add ha_r) ha_sv,
      ← intervalIntegral.integral_add (((ha_s.add ha_i).add ha_r).add ha_sv) ha_iv,
      ← intervalIntegral.integral_add ((((ha_s.add ha_i).add ha_r).add ha_sv).add ha_iv) ha_rv]
    have hzero : (fun s =>
        (-((∑ j, (m.betaUU g j * (x s j).i + m.betaUV g j * (x s j).iv)) * (x s g).s) -
            susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s)) +
        ((∑ j, (m.betaUU g j * (x s j).i + m.betaUV g j * (x s j).iv)) * (x s g).s -
            m.muU g * (x s g).i) +
        m.muU g * (x s g).i +
        (-((∑ j, (m.betaVU g j * (x s j).i + m.betaVV g j * (x s j).iv)) * (x s g).sv) +
            susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s)) +
        ((∑ j, (m.betaVU g j * (x s j).i + m.betaVV g j * (x s j).iv)) * (x s g).sv -
            m.muV g * (x s g).iv) +
        m.muV g * (x s g).iv) = fun _ => (0 : ℝ) := by
      funext s; ring
    rw [hzero, intervalIntegral.integral_zero]
  have hinit := (hm.initial g).2.2
  linarith

private lemma mass_le_size {m : Model ι} (hm : m.Valid) {u : ι → ℝ → ℝ}
    {x : ℝ → ι → Mass} (hx : m.Solves u x) (g : ι) {t : ℝ} (ht : 0 ≤ t) :
    (x t g).s ≤ m.size g ∧ (x t g).i ≤ m.size g ∧ (x t g).r ≤ m.size g ∧
    (x t g).sv ≤ m.size g ∧ (x t g).iv ≤ m.size g ∧ (x t g).rv ≤ m.size g := by
  have hnn := (hx g).1 t ht
  have htot := mass_total_eq_size hm hx g ht
  rcases hnn with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Force of infection on unvaccinated individuals in group `g`. -/
private noncomputable def foiU (m : Model ι) (x : ℝ → ι → Mass) (g : ι) (t : ℝ) : ℝ :=
  ∑ j, (m.betaUU g j * (x t j).i + m.betaUV g j * (x t j).iv)

/-- Force of infection on vaccinated individuals in group `g`. -/
private noncomputable def foiV (m : Model ι) (x : ℝ → ι → Mass) (g : ι) (t : ℝ) : ℝ :=
  ∑ j, (m.betaVU g j * (x t j).i + m.betaVV g j * (x t j).iv)

/-- Cumulative force of infection on unvaccinated individuals in group `g`. -/
private noncomputable def cumFoiU (m : Model ι) (x : ℝ → ι → Mass) (g : ι)
    (t : ℝ) : ℝ :=
  ∑ j, (m.betaUU g j / m.muU j * (x t j).r + m.betaUV g j / m.muV j * (x t j).rv)

/-- Cumulative force of infection on vaccinated individuals in group `g`. -/
private noncomputable def cumFoiV (m : Model ι) (x : ℝ → ι → Mass) (g : ι)
    (t : ℝ) : ℝ :=
  ∑ j, (m.betaVU g j / m.muU j * (x t j).r + m.betaVV g j / m.muV j * (x t j).rv)

private lemma foiV_le_foiU {m : Model ι} (hm : m.Valid) {u : ι → ℝ → ℝ}
    {x : ℝ → ι → Mass}
    (hx : m.Solves u x) (g : ι) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ foiV m x g t ∧ foiV m x g t ≤ foiU m x g t := by
  constructor
  · refine Finset.sum_nonneg fun j _ => ?_
    have hp := hm.protection g j
    have hnn := (hx j).1 t ht
    have hvu : 0 ≤ m.betaVU g j := hp.1.trans hp.2.2.1
    nlinarith [hp.1, hvu, hnn.2.1, hnn.2.2.2.2.1]
  · refine Finset.sum_le_sum fun j _ => ?_
    have hp := hm.protection g j
    have hnn := (hx j).1 t ht
    nlinarith [hp.2.1, hp.2.2.2.2, hnn.2.1, hnn.2.2.2.2.1]

private lemma cumFoiU_balance {m : Model ι} (hm : m.Valid) {u : ι → ℝ → ℝ}
    {x : ℝ → ι → Mass}
    (hx : m.Solves u x) (g : ι) : Balance (cumFoiU m x g) (foiU m x g) 0 := by
  intro t ht
  have hint_j : ∀ j : ι, IntervalIntegrable
      (fun s => m.betaUU g j * (x s j).i + m.betaUV g j * (x s j).iv) volume 0 t := by
    intro j
    have hr := ((hx j).2.2.2.1 t ht).1
    have hrv := ((hx j).2.2.2.2.2.2 t ht).1
    have hmuU := (hm.removal j).1
    have hmuV : 0 < m.muV j := lt_of_lt_of_le hmuU (hm.removal j).2
    have hi : IntervalIntegrable (fun s => (x s j).i) volume 0 t := by
      have h := hr.const_mul (m.muU j)⁻¹
      simpa [inv_mul_cancel_left₀ hmuU.ne'] using h
    have hiv : IntervalIntegrable (fun s => (x s j).iv) volume 0 t := by
      have h := hrv.const_mul (m.muV j)⁻¹
      simpa [inv_mul_cancel_left₀ hmuV.ne'] using h
    exact (hi.const_mul (m.betaUU g j)).add (hiv.const_mul (m.betaUV g j))
  refine ⟨?_, ?_⟩
  · have h := IntervalIntegrable.sum Finset.univ (fun j _ => hint_j j)
    have hfun : (∑ j : ι, fun s => m.betaUU g j * (x s j).i + m.betaUV g j * (x s j).iv) =
        foiU m x g := by
      funext s; simp [foiU]
    rwa [hfun] at h
  · rw [zero_add]
    unfold cumFoiU foiU
    rw [intervalIntegral.integral_finsetSum (fun j _ => hint_j j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hr := ((hx j).2.2.2.1 t ht).2
    have hrv := ((hx j).2.2.2.2.2.2 t ht).2
    dsimp only at hr hrv
    have hmuU := (hm.removal j).1
    have hmuV : 0 < m.muV j := lt_of_lt_of_le hmuU (hm.removal j).2
    have hi_int : IntervalIntegrable (fun s => (x s j).i) volume 0 t := by
      have h := ((hx j).2.2.2.1 t ht).1.const_mul (m.muU j)⁻¹
      simpa [inv_mul_cancel_left₀ hmuU.ne'] using h
    have hiv_int : IntervalIntegrable (fun s => (x s j).iv) volume 0 t := by
      have h := ((hx j).2.2.2.2.2.2 t ht).1.const_mul (m.muV j)⁻¹
      simpa [inv_mul_cancel_left₀ hmuV.ne'] using h
    rw [intervalIntegral.integral_add (hi_int.const_mul _) (hiv_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [zero_add, intervalIntegral.integral_const_mul] at hr hrv
    rw [hr, hrv]
    field_simp [hmuU.ne', hmuV.ne']

private lemma cumFoiV_balance {m : Model ι} (hm : m.Valid) {u : ι → ℝ → ℝ}
    {x : ℝ → ι → Mass}
    (hx : m.Solves u x) (g : ι) : Balance (cumFoiV m x g) (foiV m x g) 0 := by
  intro t ht
  have hint_j : ∀ j : ι, IntervalIntegrable
      (fun s => m.betaVU g j * (x s j).i + m.betaVV g j * (x s j).iv) volume 0 t := by
    intro j
    have hr := ((hx j).2.2.2.1 t ht).1
    have hrv := ((hx j).2.2.2.2.2.2 t ht).1
    have hmuU := (hm.removal j).1
    have hmuV : 0 < m.muV j := lt_of_lt_of_le hmuU (hm.removal j).2
    have hi : IntervalIntegrable (fun s => (x s j).i) volume 0 t := by
      have h := hr.const_mul (m.muU j)⁻¹
      simpa [inv_mul_cancel_left₀ hmuU.ne'] using h
    have hiv : IntervalIntegrable (fun s => (x s j).iv) volume 0 t := by
      have h := hrv.const_mul (m.muV j)⁻¹
      simpa [inv_mul_cancel_left₀ hmuV.ne'] using h
    exact (hi.const_mul (m.betaVU g j)).add (hiv.const_mul (m.betaVV g j))
  refine ⟨?_, ?_⟩
  · have h := IntervalIntegrable.sum Finset.univ (fun j _ => hint_j j)
    have hfun : (∑ j : ι, fun s => m.betaVU g j * (x s j).i + m.betaVV g j * (x s j).iv) =
        foiV m x g := by
      funext s; simp [foiV]
    rwa [hfun] at h
  · rw [zero_add]
    unfold cumFoiV foiV
    rw [intervalIntegral.integral_finsetSum (fun j _ => hint_j j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hr := ((hx j).2.2.2.1 t ht).2
    have hrv := ((hx j).2.2.2.2.2.2 t ht).2
    dsimp only at hr hrv
    have hmuU := (hm.removal j).1
    have hmuV : 0 < m.muV j := lt_of_lt_of_le hmuU (hm.removal j).2
    have hi_int : IntervalIntegrable (fun s => (x s j).i) volume 0 t := by
      have h := ((hx j).2.2.2.1 t ht).1.const_mul (m.muU j)⁻¹
      simpa [inv_mul_cancel_left₀ hmuU.ne'] using h
    have hiv_int : IntervalIntegrable (fun s => (x s j).iv) volume 0 t := by
      have h := ((hx j).2.2.2.2.2.2 t ht).1.const_mul (m.muV j)⁻¹
      simpa [inv_mul_cancel_left₀ hmuV.ne'] using h
    rw [intervalIntegral.integral_add (hi_int.const_mul _) (hiv_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [zero_add, intervalIntegral.integral_const_mul] at hr hrv
    rw [hr, hrv]
    field_simp [hmuU.ne', hmuV.ne']

private lemma foi_bound {m : Model ι} (hm : m.Valid) {u : ι → ℝ → ℝ} {x : ℝ → ι → Mass}
    (hx : m.Solves u x) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ g t, 0 ≤ t → |foiU m x g t| ≤ M ∧ |foiV m x g t| ≤ M := by
  let M : ℝ := ∑ g : ι, ∑ j : ι, (m.betaUU g j + m.betaUV g j)
  have hM : 0 ≤ M := Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun j _ => by
    have hp := hm.protection g j
    have huv : 0 ≤ m.betaUV g j := hp.1.trans hp.2.1
    have huu : 0 ≤ m.betaUU g j := huv.trans hp.2.2.2.1
    linarith
  refine ⟨M, hM, fun g t ht => ?_⟩
  have hfv := foiV_le_foiU hm hx g ht
  have hle : foiU m x g t ≤ M := by
    have hg : foiU m x g t ≤ ∑ j : ι, (m.betaUU g j + m.betaUV g j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hp := hm.protection g j
      have huv : 0 ≤ m.betaUV g j := hp.1.trans hp.2.1
      have huu : 0 ≤ m.betaUU g j := huv.trans hp.2.2.2.1
      have hle_j := mass_le_size hm hx j ht
      have hsz := model_size_le_one hm j
      nlinarith [hle_j.2.1, hle_j.2.2.2.2.1]
    exact hg.trans (Finset.single_le_sum
      (f := fun g' => ∑ j : ι, (m.betaUU g' j + m.betaUV g' j))
      (fun g' _ => Finset.sum_nonneg fun j _ => by
        have hp := hm.protection g' j
        have huv : 0 ≤ m.betaUV g' j := hp.1.trans hp.2.1
        have huu : 0 ≤ m.betaUU g' j := huv.trans hp.2.2.2.1
        linarith) (Finset.mem_univ g))
  exact ⟨by rw [abs_of_nonneg (hfv.1.trans hfv.2)]; exact hle,
    by rw [abs_of_nonneg hfv.1]; exact hfv.2.trans hle⟩

private lemma cumFoi_ac {m : Model ι} (hm : m.Valid) {u : ι → ℝ → ℝ}
    {x : ℝ → ι → Mass}
    (hx : m.Solves u x) (g : ι) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (cumFoiU m x g) 0 T ∧
    AbsolutelyContinuousOnInterval (cumFoiV m x g) 0 T := by
  obtain ⟨M, hM, hbd⟩ := foi_bound hm hx
  exact ⟨balance_ac hT hM (cumFoiU_balance hm hx g) (fun t ht => (hbd g t ht.1).1),
    balance_ac hT hM (cumFoiV_balance hm hx g) (fun t ht => (hbd g t ht.1).2)⟩

/-- Minimal assumptions on vaccination rates `u` needed to solve the model and analyze its
trajectories on `[0, ∞)` without presupposing uniqueness or terminal limits. -/
private structure RateAdmissible (m : Model ι) (u : ι → ℝ → ℝ) : Prop where
  integrable : ∀ g, Integrable (u g)
  bounded : ∀ g, ∃ K : ℝ, ∀ t, |u g t| ≤ K
  nonneg : ∀ g t, 0 ≤ t → 0 ≤ u g t
  groupCap : ∀ g t, 0 ≤ t → doses (u g) t ≤ m.size g

private lemma rateAdmissible {m : Model ι} {P : Program ι} (hP : Admissible m P) :
    RateAdmissible m P.rate :=
  ⟨hP.integrable, hP.bounded, hP.nonneg, hP.groupCap⟩

/-- Closed-form formula for unvaccinated susceptibles `S_g(t)`. -/
private lemma susceptible_formula {m : Model ι} (hm : m.Valid) {u : ι → ℝ → ℝ}
    (hu : RateAdmissible m u) {x : ℝ → ι → Mass} (hx : m.Solves u x)
    (g : ι) {t : ℝ} (ht : 0 ≤ t) :
    (x t g).s =
      (m.initialS g / m.size g) * (m.size g - doses (u g) t) *
        Real.exp (-cumFoiU m x g t) := by
  have hS_bal := (hx g).2.1
  have hW_bal := doses_balance fun r _ => (hu.integrable g).intervalIntegrable
  have hΛ_bal := cumFoiU_balance hm hx g
  -- First prove the formula whenever `doses (u g) t < m.size g`
  have hlt_case : ∀ r ≥ 0, doses (u g) r < m.size g →
      (x r g).s =
        (m.initialS g / m.size g) * (m.size g - doses (u g) r) *
          Real.exp (-cumFoiU m x g r) := by
    intro r hr hlt
    have hrem_pos : ∀ s ∈ Icc 0 r, m.size g - doses (u g) r ≤ m.size g - doses (u g) s :=
      fun s hs => by
        have hmono := doses_mono (fun τ _ => (hu.integrable g).intervalIntegrable)
          (hu.nonneg g) hs.1 hr hs.2
        linarith
    have hδ : 0 < m.size g - doses (u g) r := sub_pos.mpr hlt
    obtain ⟨K, hK⟩ := hu.bounded g
    have hK_nn : 0 ≤ K := le_trans (abs_nonneg _) (hK 0)
    obtain ⟨M, hM, hfoi⟩ := foi_bound hm hx
    -- `S_g` is Lipschitz hence AC on `[0, r]`
    have hS_ac : AbsolutelyContinuousOnInterval (fun s => (x s g).s) 0 r := by
      have hsz_nn := model_size_nonneg hm g
      refine balance_ac hr (by positivity : 0 ≤ M * m.size g + K * m.size g /
        (m.size g - doses (u g) r)) hS_bal fun s hs => ?_
      have hnn := (hx g).1 s hs.1
      have hle := mass_le_size hm hx g hs.1
      have hrem : m.size g - doses (u g) r ≤ m.size g - doses (u g) s := hrem_pos s hs
      have hv_bd : |susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s)| ≤
          K * m.size g / (m.size g - doses (u g) r) := by
        unfold susceptibleDoses
        rw [abs_div, abs_mul, abs_of_pos (lt_of_lt_of_le hδ hrem), abs_of_nonneg hnn.1]
        have h1 : |u g s| * (x s g).s ≤ K * m.size g :=
          mul_le_mul (hK s) hle.1 hnn.1 hK_nn
        exact (div_le_div_of_nonneg_right h1 (lt_of_lt_of_le hδ hrem).le).trans
          (div_le_div_of_nonneg_left (mul_nonneg hK_nn (model_size_nonneg hm g)) hδ hrem)
      have ha_bd : |foiU m x g s * (x s g).s| ≤ M * m.size g := by
        rw [abs_mul, abs_of_nonneg hnn.1]
        exact mul_le_mul (hfoi g s hs.1).1 hle.1 hnn.1 hM
      calc
        |-(foiU m x g s * (x s g).s) -
            susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s)|
            ≤ |-(foiU m x g s * (x s g).s)| +
              |susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s)| :=
              abs_sub _ _
        _ = |foiU m x g s * (x s g).s| +
              |susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s)| := by
              rw [abs_neg]
        _ ≤ M * m.size g + K * m.size g / (m.size g - doses (u g) r) := add_le_add ha_bd hv_bd
    -- `invRem(s) = (N_g - W_g(s))⁻¹` is AC on `[0, r]`
    have hinv_ac : AbsolutelyContinuousOnInterval
        (fun s => (m.size g - doses (u g) s)⁻¹) 0 r := by
      have hW_lip : LipschitzOnWith K.toNNReal (doses (u g)) (Icc 0 r) :=
        balance_lipschitzOn hr hK_nn hW_bal (fun s _ => hK s)
      have hlip : LipschitzOnWith (K / (m.size g - doses (u g) r) ^ 2).toNNReal
          (fun s => (m.size g - doses (u g) s)⁻¹) (uIcc 0 r) := by
        rw [uIcc_of_le hr, lipschitzOnWith_iff_dist_le_mul]
        intro s₁ hs₁ s₂ hs₂
        have h1 := lt_of_lt_of_le hδ (hrem_pos s₁ hs₁)
        have h2 := lt_of_lt_of_le hδ (hrem_pos s₂ hs₂)
        rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
        rw [inv_sub_inv h1.ne' h2.ne', abs_div, abs_mul, abs_of_pos h1, abs_of_pos h2]
        have hnum : |m.size g - doses (u g) s₂ - (m.size g - doses (u g) s₁)| ≤
            K * dist s₁ s₂ := by
          have := lipschitzOnWith_iff_dist_le_mul.mp hW_lip s₁ hs₁ s₂ hs₂
          rw [Real.coe_toNNReal K hK_nn, Real.dist_eq] at this
          rwa [show m.size g - doses (u g) s₂ - (m.size g - doses (u g) s₁) =
            doses (u g) s₁ - doses (u g) s₂ by ring]
        have hden : (m.size g - doses (u g) r) ^ 2 ≤
            (m.size g - doses (u g) s₁) * (m.size g - doses (u g) s₂) := by
          rw [sq]
          exact mul_le_mul (hrem_pos s₁ hs₁) (hrem_pos s₂ hs₂) hδ.le h1.le
        calc
          |m.size g - doses (u g) s₂ - (m.size g - doses (u g) s₁)| /
              ((m.size g - doses (u g) s₁) * (m.size g - doses (u g) s₂))
              ≤ (K * dist s₁ s₂) /
                ((m.size g - doses (u g) s₁) * (m.size g - doses (u g) s₂)) :=
                div_le_div_of_nonneg_right hnum (mul_pos h1 h2).le
          _ ≤ (K * dist s₁ s₂) / (m.size g - doses (u g) r) ^ 2 :=
                div_le_div_of_nonneg_left (mul_nonneg hK_nn dist_nonneg) (sq_pos_of_pos hδ) hden
          _ = K / (m.size g - doses (u g) r) ^ 2 * dist s₁ s₂ := by ring
      exact hlip.absolutelyContinuousOnInterval
    -- `exp(cumFoiU(s))` is AC on `[0, r]`
    have hexp_ac :
        AbsolutelyContinuousOnInterval (fun s => Real.exp (cumFoiU m x g s)) 0 r := by
      have hΛ_lip : LipschitzOnWith M.toNNReal (cumFoiU m x g) (Icc 0 r) :=
        balance_lipschitzOn hr hM hΛ_bal (fun s hs => (hfoi g s hs.1).1)
      have hΛ_le : ∀ s ∈ Icc 0 r, cumFoiU m x g s ≤ M * r := fun s hs => by
        have := (hΛ_bal s hs.1).2
        rw [this, zero_add]
        have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
          (f := foiU m x g) (a := 0) (b := s) fun τ hτ => by
            rw [uIoc_of_le hs.1] at hτ
            simpa only [Real.norm_eq_abs] using (hfoi g τ hτ.1.le).1
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hbd_int
        exact (le_abs_self _).trans (hbd_int.trans (mul_le_mul_of_nonneg_left hs.2 hM))
      have hlip : LipschitzOnWith (Real.exp (M * r) * M).toNNReal
          (fun s => Real.exp (cumFoiU m x g s)) (uIcc 0 r) := by
        rw [uIcc_of_le hr, lipschitzOnWith_iff_dist_le_mul]
        intro s₁ hs₁ s₂ hs₂
        rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
        have hexp_lip : |Real.exp (cumFoiU m x g s₁) - Real.exp (cumFoiU m x g s₂)| ≤
            Real.exp (M * r) * |cumFoiU m x g s₁ - cumFoiU m x g s₂| := by
          have h1 : ∀ a b : ℝ, a ≤ M * r → b ≤ M * r →
              |Real.exp a - Real.exp b| ≤ Real.exp (M * r) * |a - b| := by
            intro a b ha hb
            wlog hab : a ≤ b generalizing a b
            · rw [abs_sub_comm, abs_sub_comm a b]; exact this b a hb ha (le_of_not_ge hab)
            rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)),
              abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
            have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (f := Real.exp) (f' := Real.exp) (s := Icc a b) (C := Real.exp (M * r))
              (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
              (fun z hz => by
                rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
                exact Real.exp_le_exp.mpr (hz.2.trans hb))
              (convex_Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
            simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab),
              abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab))] using hmvt
          exact h1 _ _ (hΛ_le s₁ hs₁) (hΛ_le s₂ hs₂)
        have hΛ_d := lipschitzOnWith_iff_dist_le_mul.mp hΛ_lip s₁ hs₁ s₂ hs₂
        rw [Real.coe_toNNReal M hM, Real.dist_eq] at hΛ_d
        calc
          |Real.exp (cumFoiU m x g s₁) - Real.exp (cumFoiU m x g s₂)|
              ≤ Real.exp (M * r) * |cumFoiU m x g s₁ - cumFoiU m x g s₂| := hexp_lip
          _ ≤ Real.exp (M * r) * (M * dist s₁ s₂) :=
              mul_le_mul_of_nonneg_left hΛ_d (Real.exp_pos _).le
          _ = Real.exp (M * r) * M * dist s₁ s₂ := by ring
      exact hlip.absolutelyContinuousOnInterval
    -- Product `Q(s) = S_g(s) * (N_g - W_g(s))⁻¹ * exp(Λ^U_g(s))` is AC with a.e. derivative 0
    let Q : ℝ → ℝ := fun s =>
      (x s g).s * (m.size g - doses (u g) s)⁻¹ * Real.exp (cumFoiU m x g s)
    have hQ_ac : AbsolutelyContinuousOnInterval Q 0 r := (hS_ac.fun_mul hinv_ac).fun_mul hexp_ac
    have hQ_zero : ∀ᵐ s, s ∈ uIcc 0 r → HasDerivAt Q 0 s := by
      rw [uIcc_of_le hr]
      have hioo : ∀ᵐ s ∂volume.restrict (Ioo 0 r), HasDerivAt Q 0 s := by
        filter_upwards [balance_ae_hasDerivAt hr hS_bal, balance_ae_hasDerivAt hr hW_bal,
          balance_ae_hasDerivAt hr hΛ_bal, ae_restrict_mem measurableSet_Ioo]
          with s hdS hdW hdΛ hs
        have hrem_pos_s : 0 < m.size g - doses (u g) s :=
          lt_of_lt_of_le hδ (hrem_pos s ⟨hs.1.le, hs.2.le⟩)
        have hd_inv : HasDerivAt (fun τ => (m.size g - doses (u g) τ)⁻¹)
            (u g s / (m.size g - doses (u g) s) ^ 2) s := by
          have h1 : HasDerivAt (fun τ => m.size g - doses (u g) τ) (-u g s) s :=
            hdW.const_sub (m.size g)
          convert h1.inv hrem_pos_s.ne' using 1
          ring
        have hd_exp : HasDerivAt (fun τ => Real.exp (cumFoiU m x g τ))
            (Real.exp (cumFoiU m x g s) * foiU m x g s) s :=
          hdΛ.exp
        have hdQ := (hdS.fun_mul hd_inv).fun_mul hd_exp
        convert hdQ using 1
        unfold susceptibleDoses foiU
        field_simp [hrem_pos_s.ne']
        ring
      have h0 : ∀ᵐ s : ℝ, s ≠ 0 :=
        measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0 : ℝ))
      have hr_ae : ∀ᵐ s : ℝ, s ≠ r :=
        measure_eq_zero_iff_ae_notMem.mp (measure_singleton r)
      rw [ae_restrict_iff' measurableSet_Ioo] at hioo
      filter_upwards [hioo, h0, hr_ae] with s hs hs0 hsr hmem
      exact hs ⟨lt_of_le_of_ne hmem.1 hs0.symm, lt_of_le_of_ne hmem.2 hsr⟩
    obtain ⟨C, hC⟩ := hQ_ac.const_of_ae_hasDerivAt_zero hQ_zero
    have hQ_eq : Q r = Q 0 := (hC r right_mem_uIcc).trans (hC 0 left_mem_uIcc).symm
    have hS0 : (x 0 g).s = m.initialS g := by simpa using (hS_bal 0 le_rfl).2
    have hW0 : doses (u g) 0 = 0 := by simp [doses]
    have hΛ0 : cumFoiU m x g 0 = 0 := by simpa using (hΛ_bal 0 le_rfl).2
    dsimp only [Q] at hQ_eq
    rw [hS0, hW0, hΛ0, sub_zero, Real.exp_zero, mul_one] at hQ_eq
    have hrem_r : m.size g - doses (u g) r ≠ 0 := hδ.ne'
    have hexp_r : Real.exp (cumFoiU m x g r) ≠ 0 := (Real.exp_pos _).ne'
    rw [Real.exp_neg]
    have h1 : (x r g).s =
        (m.initialS g / m.size g) * (m.size g - doses (u g) r) /
          Real.exp (cumFoiU m x g r) := by
      have hmul := congrArg (fun z => z * (m.size g - doses (u g) r) /
        Real.exp (cumFoiU m x g r)) hQ_eq
      field_simp [hrem_r, hexp_r] at hmul ⊢
      linarith
    rw [h1, div_eq_mul_inv]
  -- Now handle both `doses < m.size g` and `doses = m.size g`
  have hle_sz : doses (u g) t ≤ m.size g := hu.groupCap g t ht
  rcases lt_or_eq_of_le hle_sz with hlt | heq
  · exact hlt_case t ht hlt
  · rw [heq, sub_self, mul_zero, zero_mul]
    by_cases hN0 : m.size g = 0
    · have hnn := (hx g).1 t ht
      have hle := mass_le_size hm hx g ht
      linarith [hnn.1, hle.1]
    · have hNpos : 0 < m.size g := lt_of_le_of_ne (model_size_nonneg hm g) (Ne.symm hN0)
      let D : Set ℝ := {s ∈ Icc 0 t | doses (u g) s = m.size g}
      have hW_cont : ContinuousOn (doses (u g)) (Icc 0 t) :=
        doses_continuousOn (fun r _ => (hu.integrable g).intervalIntegrable) ht
      have hD_comp : IsCompact D :=
        isCompact_Icc.of_isClosed_subset
          (isClosed_Icc.isClosed_eq hW_cont continuousOn_const) (fun _ h => h.1)
      obtain ⟨tStar, htStar_mem, htStar_min⟩ :=
        hD_comp.exists_isLeast ⟨t, ⟨⟨ht, le_rfl⟩, heq⟩⟩
      have htStar_pos : 0 < tStar := by
        by_contra h0
        have he0 : tStar = 0 := le_antisymm (not_lt.mp h0) htStar_mem.1.1
        have := htStar_mem.2
        rw [he0, show doses (u g) 0 = 0 by simp [doses]] at this
        linarith
      -- `S_g(tStar) = 0` by left continuity along `s_k = (1 - 1/(k+2)) * tStar`
      have hS_tStar : (x tStar g).s = 0 := by
        let seq : ℕ → ℝ := fun k => (1 - 1 / (k + 2 : ℝ)) * tStar
        have hseq_lt : ∀ k, seq k < tStar := fun k => by
          dsimp only [seq]
          have : (0 : ℝ) < 1 / (k + 2 : ℝ) := by positivity
          nlinarith
        have hseq_nn : ∀ k, 0 ≤ seq k := fun k => by
          dsimp only [seq]
          have : (1 : ℝ) / (k + 2 : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          nlinarith
        have hseq_tendsto : Tendsto seq atTop (𝓝[Icc 0 t] tStar) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun k =>
            ⟨hseq_nn k, (hseq_lt k).le.trans htStar_mem.1.2⟩⟩
          have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 2 : ℝ)) atTop (𝓝 0) := by
            simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h1 : Tendsto (fun k : ℕ => 1 - (1 : ℝ) / (k + 2 : ℝ)) atTop (𝓝 1) := by
            simpa using tendsto_const_nhds.sub hinv
          simpa [seq] using h1.mul (tendsto_const_nhds (x := tStar))
        have hS_lim : Tendsto (fun k => (x (seq k) g).s) atTop (𝓝 (x tStar g).s) :=
          (balance_continuousOn ht hS_bal tStar htStar_mem.1).tendsto.comp hseq_tendsto
        have hW_lim : Tendsto (fun k => m.size g - doses (u g) (seq k)) atTop (𝓝 0) := by
          have h := (hW_cont tStar htStar_mem.1).tendsto.comp hseq_tendsto
          have := (tendsto_const_nhds (x := m.size g)).sub h
          simpa [htStar_mem.2] using this
        have hΛ_lim : Tendsto (fun k => Real.exp (-cumFoiU m x g (seq k))) atTop
            (𝓝 (Real.exp (-cumFoiU m x g tStar))) :=
          ((Real.continuous_exp.comp continuous_neg).continuousAt.tendsto).comp
            ((balance_continuousOn ht hΛ_bal tStar htStar_mem.1).tendsto.comp hseq_tendsto)
        have hRHS_lim : Tendsto (fun k => (m.initialS g / m.size g) *
            (m.size g - doses (u g) (seq k)) *
            Real.exp (-cumFoiU m x g (seq k))) atTop (𝓝 0) := by
          have h := ((tendsto_const_nhds (x := m.initialS g / m.size g)).mul hW_lim).mul hΛ_lim
          simpa using h
        have heq_seq : ∀ k, (x (seq k) g).s = (m.initialS g / m.size g) *
            (m.size g - doses (u g) (seq k)) * Real.exp (-cumFoiU m x g (seq k)) := by
          intro k
          refine hlt_case (seq k) (hseq_nn k) ?_
          refine lt_of_le_of_ne (hu.groupCap g (seq k) (hseq_nn k)) ?_
          intro heq_k
          have hmem_D : seq k ∈ D :=
            ⟨⟨hseq_nn k, (hseq_lt k).le.trans htStar_mem.1.2⟩, heq_k⟩
          linarith [htStar_min hmem_D, hseq_lt k]
        simp_rw [heq_seq] at hS_lim
        exact tendsto_nhds_unique hS_lim hRHS_lim
      -- `S_g` is antitone on `Ici 0` and nonnegative, so `S_g(t) = 0`
      have hS_anti : AntitoneOn (fun r => (x r g).s) (Ici 0) := by
        refine balance_antitoneOn_of_nonpos hS_bal fun r hr => ?_
        have hnn := (hx g).1 r hr
        have hfu := (foiV_le_foiU hm hx g hr).1.trans (foiV_le_foiU hm hx g hr).2
        have hv : 0 ≤
            susceptibleDoses (u g r) (x r g).s (m.size g - doses (u g) r) :=
          div_nonneg (mul_nonneg (hu.nonneg g r hr) hnn.1) (sub_nonneg.mpr (hu.groupCap g r hr))
        unfold foiU at hfu
        dsimp only
        nlinarith [hfu, hnn.1, hv]
      have hle0 : (x t g).s ≤ 0 :=
        (hS_anti htStar_mem.1.1 ht htStar_mem.1.2).trans hS_tStar.le
      exact le_antisymm hle0 ((hx g).1 t ht).1

/-- Almost everywhere on `[0, T]`, the susceptible vaccination flow equals
`(S_{0,g} / N_g) * u_g(s) * exp(-Λ^U_g(s))`. -/
private lemma susceptibleDoses_ae_eq {m : Model ι} (hm : m.Valid) {u : ι → ℝ → ℝ}
    (hu : RateAdmissible m u) {x : ℝ → ι → Mass} (hx : m.Solves u x)
    (g : ι) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T),
      susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s) =
        (m.initialS g / m.size g) * u g s * Real.exp (-cumFoiU m x g s) := by
  by_cases hN0 : m.size g = 0
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hS0 : (x s g).s = 0 := by
      have hnn := (hx g).1 s hs.1
      have hle := mass_le_size hm hx g hs.1
      linarith [hnn.1, hle.1]
    simp [susceptibleDoses, hS0, hN0]
  · have hW_bal := doses_balance fun r _ => (hu.integrable g).intervalIntegrable
    have hlt_eq : ∀ s ∈ Icc 0 T, doses (u g) s < m.size g →
        susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s) =
          (m.initialS g / m.size g) * u g s * Real.exp (-cumFoiU m x g s) := by
      intro s hs hlt
      rw [susceptible_formula hm hu hx g hs.1]
      unfold susceptibleDoses
      have hne : m.size g - doses (u g) s ≠ 0 := (sub_pos.mpr hlt).ne'
      field_simp [hne]
    by_cases hWT : doses (u g) T < m.size g
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hmono := doses_mono (fun r _ => (hu.integrable g).intervalIntegrable)
        (hu.nonneg g) hs.1 hT hs.2
      exact hlt_eq s hs (lt_of_le_of_lt hmono hWT)
    · have hWTeq : doses (u g) T = m.size g :=
        le_antisymm (hu.groupCap g T hT) (not_lt.mp hWT)
      let D : Set ℝ := {s ∈ Icc 0 T | doses (u g) s = m.size g}
      have hW_cont : ContinuousOn (doses (u g)) (Icc 0 T) :=
        doses_continuousOn (fun r _ => (hu.integrable g).intervalIntegrable) hT
      have hD_comp : IsCompact D :=
        isCompact_Icc.of_isClosed_subset
          (isClosed_Icc.isClosed_eq hW_cont continuousOn_const) (fun _ h => h.1)
      obtain ⟨tStar, htStar_mem, htStar_min⟩ :=
        hD_comp.exists_isLeast ⟨T, ⟨⟨hT, le_rfl⟩, hWTeq⟩⟩
      have hu_zero_after : ∀ᵐ s ∂volume.restrict (Icc tStar T), u g s = 0 := by
        have hint : IntegrableOn (u g) (Icc tStar T) volume :=
          (hu.integrable g).integrableOn
        have hzero_int : ∫ s in Icc tStar T, u g s = 0 := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le htStar_mem.1.2]
          have hsub := balance_sub htStar_mem.1.1 hT hW_bal
          rw [hWTeq, htStar_mem.2, sub_self] at hsub
          exact hsub.symm
        exact (integral_eq_zero_iff_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Icc fun s hs =>
            hu.nonneg g s (htStar_mem.1.1.trans hs.1)) hint).mp hzero_int
      have hae_after : ∀ᵐ s ∂volume.restrict (Icc 0 T),
          s ∈ Icc tStar T → u g s = 0 := by
        rw [ae_restrict_iff' measurableSet_Icc]
        rw [ae_restrict_iff' measurableSet_Icc] at hu_zero_after
        filter_upwards [hu_zero_after] with s hs _ hs2
        exact hs hs2
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_after] with s hs hafter
      by_cases hlt : s < tStar
      · refine hlt_eq s hs (lt_of_le_of_ne (hu.groupCap g s hs.1) fun heq => ?_)
        linarith [htStar_min ⟨hs, heq⟩]
      · have hs_ge : tStar ≤ s := not_lt.mp hlt
        have hu0 : u g s = 0 := hafter ⟨hs_ge, hs.2⟩
        simp [susceptibleDoses, hu0]

private lemma exp_ac_of_lipschitzOn {f : ℝ → ℝ} {a b K B : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hlip : LipschitzOnWith K.toNNReal f (Icc a b)) (hB : ∀ s ∈ Icc a b, f s ≤ B) :
    AbsolutelyContinuousOnInterval (fun s => Real.exp (f s)) a b := by
  have hlip' : LipschitzOnWith (Real.exp B * K).toNNReal (fun s => Real.exp (f s)) (uIcc a b) := by
    rw [uIcc_of_le hab, lipschitzOnWith_iff_dist_le_mul]
    intro s₁ hs₁ s₂ hs₂
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have hexp : |Real.exp (f s₁) - Real.exp (f s₂)| ≤ Real.exp B * |f s₁ - f s₂| := by
      have h1 : ∀ x y : ℝ, x ≤ B → y ≤ B →
          |Real.exp x - Real.exp y| ≤ Real.exp B * |x - y| := by
        intro x y hx hy
        wlog hxy : x ≤ y generalizing x y
        · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x hy hx (le_of_not_ge hxy)
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := Real.exp) (f' := Real.exp) (s := Icc x y) (C := Real.exp B)
          (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
          (fun z hz => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
            exact Real.exp_le_exp.mpr (hz.2.trans hy))
          (convex_Icc x y) ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩
        simpa only [Real.norm_eq_abs, abs_sub_comm (Real.exp y), abs_sub_comm y] using hmvt
      exact h1 _ _ (hB s₁ hs₁) (hB s₂ hs₂)
    have hf := lipschitzOnWith_iff_dist_le_mul.mp hlip s₁ hs₁ s₂ hs₂
    rw [Real.coe_toNNReal K hK, Real.dist_eq] at hf
    calc
      |Real.exp (f s₁) - Real.exp (f s₂)| ≤ Real.exp B * |f s₁ - f s₂| := hexp
      _ ≤ Real.exp B * (K * dist s₁ s₂) := mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le
      _ = Real.exp B * K * dist s₁ s₂ := by ring
  exact hlip'.absolutelyContinuousOnInterval

/-- Lipschitz bound `|Real.exp (-x) - Real.exp (-y)| ≤ |x - y|` for `0 ≤ x, y`. -/
private lemma abs_exp_neg_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this hy hx (le_of_not_ge hxy)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => Real.exp (-z)) (f' := fun z => -Real.exp (-z)) (s := Icc x y) (C := 1)
    (fun z _ => by
      have h := ((hasDerivAt_id' z).neg.exp).hasDerivWithinAt (s := Icc x y)
      convert h using 1
      dsimp only [Pi.neg_apply]
      ring)
    (fun z hz => by
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      exact hx.trans hz.1)
    (convex_Icc x y) ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩
  simpa only [Real.norm_eq_abs, one_mul, abs_sub_comm (Real.exp (-y)), abs_sub_comm y] using hmvt

/-- Closed-form formula for vaccinated susceptibles `S^V_g(t)`. -/
private lemma susceptibleV_formula {m : Model ι} (hm : m.Valid) {u : ι → ℝ → ℝ}
    (hu : RateAdmissible m u) {x : ℝ → ι → Mass} (hx : m.Solves u x)
    (g : ι) {t : ℝ} (ht : 0 ≤ t) :
    (x t g).sv =
      (m.initialS g / m.size g) * Real.exp (-cumFoiV m x g t) *
        ∫ s in (0 : ℝ)..t,
          u g s * Real.exp (cumFoiV m x g s - cumFoiU m x g s) := by
  have hSv_bal := (hx g).2.2.2.2.1
  have hΛV_bal := cumFoiV_balance hm hx g
  obtain ⟨K, hK⟩ := hu.bounded g
  have hK_nn : 0 ≤ K := le_trans (abs_nonneg _) (hK 0)
  obtain ⟨M, hM, hfoi⟩ := foi_bound hm hx
  have hsz_nn := model_size_nonneg hm g
  have hSv_ac : AbsolutelyContinuousOnInterval (fun s => (x s g).sv) 0 t := by
    have hbd_v : ∀ s ∈ Icc 0 t,
        |susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s)| ≤ K := by
      intro s hs
      rw [susceptible_formula hm hu hx g hs.1]
      unfold susceptibleDoses
      by_cases hrem : m.size g - doses (u g) s = 0
      · simp [hrem, hK_nn]
      · have hNpos : 0 < m.size g := by
          by_contra hle
          have hN0 : m.size g = 0 := le_antisymm (not_lt.mp hle) hsz_nn
          have hW0 : doses (u g) s = 0 :=
            le_antisymm (hN0 ▸ hu.groupCap g s hs.1) (doses_nonneg (hu.nonneg g) hs.1)
          exact hrem (by linarith)
        have heq : u g s *
            (m.initialS g / m.size g * (m.size g - doses (u g) s) *
              Real.exp (-cumFoiU m x g s)) / (m.size g - doses (u g) s) =
            (m.initialS g / m.size g) * u g s * Real.exp (-cumFoiU m x g s) := by
          field_simp [hrem]
        rw [heq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hratio : |m.initialS g / m.size g| ≤ 1 := by
          rw [abs_of_nonneg (div_nonneg (hm.initial g).1 hNpos.le), div_le_one hNpos]
          linarith [(hm.initial g).2.1, (hm.initial g).2.2]
        have hexp_le : Real.exp (-cumFoiU m x g s) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_nonpos]
          have hbal := (cumFoiU_balance hm hx g s hs.1).2
          rw [hbal, zero_add]
          exact intervalIntegral.integral_nonneg hs.1 fun τ hτ =>
            (foiV_le_foiU hm hx g hτ.1).1.trans (foiV_le_foiU hm hx g hτ.1).2
        calc
          |m.initialS g / m.size g| * |u g s| * Real.exp (-cumFoiU m x g s)
              ≤ 1 * K * 1 := mul_le_mul (mul_le_mul hratio (hK s) (abs_nonneg _) zero_le_one)
                hexp_le (Real.exp_pos _).le (by positivity)
          _ = K := by ring
    refine balance_ac ht (by positivity : 0 ≤ M * m.size g + K) hSv_bal fun s hs => ?_
    have hnn := (hx g).1 s hs.1
    have hle := mass_le_size hm hx g hs.1
    have hb_bd : |foiV m x g s * (x s g).sv| ≤ M * m.size g := by
      rw [abs_mul, abs_of_nonneg hnn.2.2.2.1]
      exact mul_le_mul (hfoi g s hs.1).2 hle.2.2.2.1 hnn.2.2.2.1 hM
    calc
      |-(foiV m x g s * (x s g).sv) +
          susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s)|
          ≤ |-(foiV m x g s * (x s g).sv)| +
            |susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s)| :=
            abs_add_le _ _
      _ = |foiV m x g s * (x s g).sv| +
            |susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s)| := by
            rw [abs_neg]
      _ ≤ M * m.size g + K := add_le_add hb_bd (hbd_v s hs)
  have hexpV_ac : AbsolutelyContinuousOnInterval
      (fun s => Real.exp (cumFoiV m x g s)) 0 t := by
    refine exp_ac_of_lipschitzOn (B := M * t) ht hM
      (balance_lipschitzOn ht hM hΛV_bal (fun s hs => (hfoi g s hs.1).2)) fun s hs => ?_
    rw [(hΛV_bal s hs.1).2, zero_add]
    have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (f := foiV m x g) (a := 0) (b := s) fun τ hτ => by
        rw [uIoc_of_le hs.1] at hτ
        simpa only [Real.norm_eq_abs] using (hfoi g τ hτ.1.le).2
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hbd_int
    exact (le_abs_self _).trans (hbd_int.trans (mul_le_mul_of_nonneg_left hs.2 hM))
  let Q : ℝ → ℝ := fun s => (x s g).sv * Real.exp (cumFoiV m x g s)
  have hQ_ac : AbsolutelyContinuousOnInterval Q 0 t := hSv_ac.fun_mul hexpV_ac
  have hftc := hQ_ac.integral_deriv_eq_sub
  have hQ0 : Q 0 = 0 := by
    have hsv0 : (x 0 g).sv = 0 := by simpa using (hSv_bal 0 le_rfl).2
    simp [Q, hsv0]
  rw [hQ0, sub_zero] at hftc
  have hderiv_ae : ∀ᵐ s ∂volume.restrict (uIoc 0 t),
      deriv Q s = (m.initialS g / m.size g) * u g s *
        Real.exp (cumFoiV m x g s - cumFoiU m x g s) := by
    rw [uIoc_of_le ht]
    have ht_ae : ∀ᵐ s : ℝ, s ≠ t := measure_eq_zero_iff_ae_notMem.mp (measure_singleton t)
    have h1 := (ae_restrict_iff' measurableSet_Ioo).mp (balance_ae_hasDerivAt ht hSv_bal)
    have h2 := (ae_restrict_iff' measurableSet_Ioo).mp (balance_ae_hasDerivAt ht hΛV_bal)
    have h3 := (ae_restrict_iff' measurableSet_Icc).mp (susceptibleDoses_ae_eq hm hu hx g ht)
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h1, h2, h3, ht_ae] with s hdSv hdΛV hv hne hs
    have hs_ioo : s ∈ Ioo 0 t := ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
    have hdQ := (hdSv hs_ioo).fun_mul (hdΛV hs_ioo).exp
    rw [hdQ.deriv, hv ⟨hs.1.le, hs.2⟩]
    unfold foiV
    rw [Real.exp_sub, Real.exp_neg]
    ring
  have hint_eq : ∫ s in (0 : ℝ)..t, deriv Q s =
      ∫ s in (0 : ℝ)..t, (m.initialS g / m.size g) * u g s *
        Real.exp (cumFoiV m x g s - cumFoiU m x g s) :=
    intervalIntegral.integral_congr_ae (by
      rw [ae_restrict_iff' measurableSet_uIoc] at hderiv_ae
      exact hderiv_ae)
  rw [hint_eq] at hftc
  have hmul : (x t g).sv = Q t * Real.exp (-cumFoiV m x g t) := by
    dsimp only [Q]
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hmul, ← hftc]
  have hpull : ∫ s in (0 : ℝ)..t, (m.initialS g / m.size g) * u g s *
      Real.exp (cumFoiV m x g s - cumFoiU m x g s) =
      (m.initialS g / m.size g) * ∫ s in (0 : ℝ)..t,
        u g s * Real.exp (cumFoiV m x g s - cumFoiU m x g s) := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  rw [hpull]
  ring

/-- Uniqueness of solutions to `m.Solves u` for any `RateAdmissible` rate `u`, proved by
combining the closed-form susceptible formulas with Gronwall's inequality on `[0, T]`. -/
private lemma solves_unique {m : Model ι} (hm : m.Valid) {u : ι → ℝ → ℝ}
    (hu : RateAdmissible m u) {x y : ℝ → ι → Mass}
    (hx : m.Solves u x) (hy : m.Solves u y) : EqOn x y (Ici 0) := by
  intro T hT
  have hT0 : 0 ≤ T := hT
  let Δ : ℝ → ℝ := fun s => ∑ g : ι, (|(x s g).i - (y s g).i| + |(x s g).iv - (y s g).iv|)
  have hΔ_cont : ContinuousOn Δ (Icc 0 T) := by
    refine continuousOn_finsetSum _ fun g _ => ContinuousOn.add ?_ ?_
    · exact ((balance_continuousOn hT0 (hx g).2.2.1).sub
        (balance_continuousOn hT0 (hy g).2.2.1)).abs
    · exact ((balance_continuousOn hT0 (hx g).2.2.2.2.2.1).sub
        (balance_continuousOn hT0 (hy g).2.2.2.2.2.1)).abs
  have hΔ_nn : ∀ s : ℝ, 0 ≤ Δ s := fun s =>
    Finset.sum_nonneg fun g _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hΔ_int : IntervalIntegrable Δ volume 0 T :=
    (uIcc_of_le hT0 ▸ hΔ_cont).intervalIntegrable
  let K : ℝ := ∑ g : ι, max (Classical.choose (hu.bounded g)) 0
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun g _ => le_max_right _ _
  have hu_bd : ∀ g s, |u g s| ≤ K := fun g s => by
    have hg := Classical.choose_spec (hu.bounded g) s
    exact hg.trans ((le_max_left _ _).trans (Finset.single_le_sum
      (fun j _ => le_max_right (Classical.choose (hu.bounded j)) 0) (Finset.mem_univ g)))
  obtain ⟨Mx, hMx, hfoix⟩ := foi_bound hm hx
  obtain ⟨My, hMy, hfoiy⟩ := foi_bound hm hy
  let M₀ : ℝ := max Mx My
  have hM₀_nn : 0 ≤ M₀ := hMx.trans (le_max_left _ _)
  let B : ℝ := ∑ g : ι, ∑ j : ι, m.betaUU g j
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun j _ => by
    have hp := hm.protection g j
    exact (hp.1.trans hp.2.1).trans hp.2.2.2.1
  have hfoi_diff : ∀ g s, |foiU m x g s - foiU m y g s| ≤ B * Δ s ∧
      |foiV m x g s - foiV m y g s| ≤ B * Δ s := by
    intro g s
    have hbg : ∑ j : ι, m.betaUU g j ≤ B := Finset.single_le_sum
      (fun g' _ => Finset.sum_nonneg fun j _ => by
        have hp := hm.protection g' j
        exact (hp.1.trans hp.2.1).trans hp.2.2.2.1) (Finset.mem_univ g)
    have hU : |foiU m x g s - foiU m y g s| ≤ B * Δ s := by
      unfold foiU
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ j : ι, |m.betaUU g j * (x s j).i + m.betaUV g j * (x s j).iv -
            (m.betaUU g j * (y s j).i + m.betaUV g j * (y s j).iv)|
            ≤ ∑ j : ι, m.betaUU g j *
                (|(x s j).i - (y s j).i| + |(x s j).iv - (y s j).iv|) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hp := hm.protection g j
              have huv : 0 ≤ m.betaUV g j := hp.1.trans hp.2.1
              have huu : m.betaUV g j ≤ m.betaUU g j := hp.2.2.2.1
              rw [show m.betaUU g j * (x s j).i + m.betaUV g j * (x s j).iv -
                  (m.betaUU g j * (y s j).i + m.betaUV g j * (y s j).iv) =
                  m.betaUU g j * ((x s j).i - (y s j).i) +
                    m.betaUV g j * ((x s j).iv - (y s j).iv) by ring]
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (huv.trans huu), abs_of_nonneg huv]
              nlinarith [abs_nonneg ((x s j).iv - (y s j).iv)]
        _ ≤ ∑ j : ι, B * (|(x s j).i - (y s j).i| + |(x s j).iv - (y s j).iv|) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
                ((Finset.single_le_sum (fun j' _ => by
                  have hp := hm.protection g j'
                  exact (hp.1.trans hp.2.1).trans hp.2.2.2.1) (Finset.mem_univ j)).trans hbg)
                (add_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = B * Δ s := by rw [← Finset.mul_sum]
    have hV : |foiV m x g s - foiV m y g s| ≤ B * Δ s := by
      unfold foiV
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ j : ι, |m.betaVU g j * (x s j).i + m.betaVV g j * (x s j).iv -
            (m.betaVU g j * (y s j).i + m.betaVV g j * (y s j).iv)|
            ≤ ∑ j : ι, m.betaUU g j *
                (|(x s j).i - (y s j).i| + |(x s j).iv - (y s j).iv|) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hp := hm.protection g j
              have hvv : 0 ≤ m.betaVV g j := hp.1
              have hvu : 0 ≤ m.betaVU g j := hvv.trans hp.2.2.1
              have hvu_uu : m.betaVU g j ≤ m.betaUU g j := hp.2.2.2.2
              have hvv_uu : m.betaVV g j ≤ m.betaUU g j := hp.2.1.trans hp.2.2.2.1
              rw [show m.betaVU g j * (x s j).i + m.betaVV g j * (x s j).iv -
                  (m.betaVU g j * (y s j).i + m.betaVV g j * (y s j).iv) =
                  m.betaVU g j * ((x s j).i - (y s j).i) +
                    m.betaVV g j * ((x s j).iv - (y s j).iv) by ring]
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_nonneg hvu, abs_of_nonneg hvv]
              nlinarith [abs_nonneg ((x s j).i - (y s j).i),
                abs_nonneg ((x s j).iv - (y s j).iv)]
        _ ≤ ∑ j : ι, B * (|(x s j).i - (y s j).i| + |(x s j).iv - (y s j).iv|) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
                ((Finset.single_le_sum (fun j' _ => by
                  have hp := hm.protection g j'
                  exact (hp.1.trans hp.2.1).trans hp.2.2.2.1) (Finset.mem_univ j)).trans hbg)
                (add_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = B * Δ s := by rw [← Finset.mul_sum]
    exact ⟨hU, hV⟩
  have hcum_diff : ∀ g r s, 0 ≤ r → r ≤ s → s ≤ T →
      |cumFoiU m x g r - cumFoiU m y g r| ≤ B * ∫ τ in (0 : ℝ)..s, Δ τ ∧
      |cumFoiV m x g r - cumFoiV m y g r| ≤ B * ∫ τ in (0 : ℝ)..s, Δ τ := by
    intro g r s hr hrs hsT
    have hrT : r ≤ T := hrs.trans hsT
    have hintU : IntervalIntegrable (fun τ => foiU m x g τ - foiU m y g τ) volume 0 r :=
      (cumFoiU_balance hm hx g r hr).1.sub (cumFoiU_balance hm hy g r hr).1
    have hintV : IntervalIntegrable (fun τ => foiV m x g τ - foiV m y g τ) volume 0 r :=
      (cumFoiV_balance hm hx g r hr).1.sub (cumFoiV_balance hm hy g r hr).1
    have hintB_r : IntervalIntegrable (fun τ => B * Δ τ) volume 0 r :=
      (hΔ_int.mono_set (by
        rw [uIcc_of_le hr, uIcc_of_le hT0]; exact Icc_subset_Icc le_rfl hrT)).const_mul B
    have hle_int : ∫ τ in (0 : ℝ)..r, Δ τ ≤ ∫ τ in (0 : ℝ)..s, Δ τ := by
      have h0r := hΔ_int.mono_set
        (by rw [uIcc_of_le hr, uIcc_of_le hT0]; exact Icc_subset_Icc le_rfl hrT)
      have hrs_int := hΔ_int.mono_set
        (by rw [uIcc_of_le hrs, uIcc_of_le hT0]; exact Icc_subset_Icc hr hsT)
      have hadd := intervalIntegral.integral_add_adjacent_intervals h0r hrs_int
      have hnn : 0 ≤ ∫ τ in r..s, Δ τ :=
        intervalIntegral.integral_nonneg hrs fun τ _ => hΔ_nn τ
      linarith
    have hU : |cumFoiU m x g r - cumFoiU m y g r| ≤ B * ∫ τ in (0 : ℝ)..s, Δ τ := by
      rw [(cumFoiU_balance hm hx g r hr).2, (cumFoiU_balance hm hy g r hr).2, zero_add, zero_add,
        ← intervalIntegral.integral_sub (cumFoiU_balance hm hx g r hr).1
          (cumFoiU_balance hm hy g r hr).1]
      refine (intervalIntegral.abs_integral_le_integral_abs hr).trans ?_
      refine (intervalIntegral.integral_mono_on hr hintU.abs hintB_r fun τ _ =>
        (hfoi_diff g τ).1).trans ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hle_int hB_nn
    have hV : |cumFoiV m x g r - cumFoiV m y g r| ≤ B * ∫ τ in (0 : ℝ)..s, Δ τ := by
      rw [(cumFoiV_balance hm hx g r hr).2, (cumFoiV_balance hm hy g r hr).2, zero_add, zero_add,
        ← intervalIntegral.integral_sub (cumFoiV_balance hm hx g r hr).1
          (cumFoiV_balance hm hy g r hr).1]
      refine (intervalIntegral.abs_integral_le_integral_abs hr).trans ?_
      refine (intervalIntegral.integral_mono_on hr hintV.abs hintB_r fun τ _ =>
        (hfoi_diff g τ).2).trans ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hle_int hB_nn
    exact ⟨hU, hV⟩
  have hS_diff : ∀ g s, s ∈ Icc 0 T →
      |(x s g).s - (y s g).s| ≤ B * ∫ τ in (0 : ℝ)..s, Δ τ ∧
      |(x s g).sv - (y s g).sv| ≤ (3 * K * T * B + B) * ∫ τ in (0 : ℝ)..s, Δ τ := by
    intro g s hs
    have hΛU_nn : ∀ z : ℝ → ι → Mass, m.Solves u z → ∀ r ≥ 0,
        0 ≤ cumFoiU m z g r :=
      fun z hz r hr => by
        rw [(cumFoiU_balance hm hz g r hr).2, zero_add]
        exact intervalIntegral.integral_nonneg hr fun τ hτ =>
          (foiV_le_foiU hm hz g hτ.1).1.trans (foiV_le_foiU hm hz g hτ.1).2
    have hΛV_nn : ∀ z : ℝ → ι → Mass, m.Solves u z → ∀ r ≥ 0,
        0 ≤ cumFoiV m z g r :=
      fun z hz r hr => by
        rw [(cumFoiV_balance hm hz g r hr).2, zero_add]
        exact intervalIntegral.integral_nonneg hr fun τ hτ => (foiV_le_foiU hm hz g hτ.1).1
    have hΛV_le_U : ∀ z : ℝ → ι → Mass, m.Solves u z → ∀ r ≥ 0,
        cumFoiV m z g r ≤ cumFoiU m z g r := fun z hz r hr => by
      rw [(cumFoiV_balance hm hz g r hr).2, (cumFoiU_balance hm hz g r hr).2, zero_add, zero_add]
      exact intervalIntegral.integral_mono_on hr
        (cumFoiV_balance hm hz g r hr).1 (cumFoiU_balance hm hz g r hr).1
        fun τ hτ => (foiV_le_foiU hm hz g hτ.1).2
    have hcoef_bd : |(m.initialS g / m.size g) * (m.size g - doses (u g) s)| ≤ 1 := by
      by_cases hN0 : m.size g = 0
      · simp [hN0]
      · have hNpos : 0 < m.size g := lt_of_le_of_ne (model_size_nonneg hm g) (Ne.symm hN0)
        have hratio_nn : 0 ≤ m.initialS g / m.size g := div_nonneg (hm.initial g).1 hNpos.le
        have hratio_le : m.initialS g / m.size g ≤ 1 := by
          rw [div_le_one hNpos]; linarith [(hm.initial g).2.1, (hm.initial g).2.2]
        have hrem_nn : 0 ≤ m.size g - doses (u g) s := sub_nonneg.mpr (hu.groupCap g s hs.1)
        have hrem_le : m.size g - doses (u g) s ≤ 1 := by
          have := doses_nonneg (hu.nonneg g) hs.1
          have := model_size_le_one hm g
          linarith
        rw [abs_of_nonneg (mul_nonneg hratio_nn hrem_nn)]
        nlinarith
    have hS : |(x s g).s - (y s g).s| ≤ B * ∫ τ in (0 : ℝ)..s, Δ τ := by
      rw [susceptible_formula hm hu hx g hs.1, susceptible_formula hm hu hy g hs.1, ← mul_sub,
        abs_mul]
      calc
        |(m.initialS g / m.size g) * (m.size g - doses (u g) s)| *
            |Real.exp (-cumFoiU m x g s) - Real.exp (-cumFoiU m y g s)|
            ≤ 1 * |cumFoiU m x g s - cumFoiU m y g s| := mul_le_mul hcoef_bd
              (abs_exp_neg_sub_le (hΛU_nn x hx s hs.1) (hΛU_nn y hy s hs.1))
              (abs_nonneg _) zero_le_one
        _ ≤ B * ∫ τ in (0 : ℝ)..s, Δ τ := by
              rw [one_mul]; exact (hcum_diff g s s hs.1 le_rfl hs.2).1
    have hratio_bd : |m.initialS g / m.size g| ≤ 1 := by
      by_cases hN0 : m.size g = 0
      · simp [hN0]
      · have hNpos : 0 < m.size g := lt_of_le_of_ne (model_size_nonneg hm g) (Ne.symm hN0)
        rw [abs_of_nonneg (div_nonneg (hm.initial g).1 hNpos.le), div_le_one hNpos]
        linarith [(hm.initial g).2.1, (hm.initial g).2.2]
    let Ix : ℝ := ∫ τ in (0 : ℝ)..s, u g τ * Real.exp (cumFoiV m x g τ - cumFoiU m x g τ)
    let Iy : ℝ := ∫ τ in (0 : ℝ)..s, u g τ * Real.exp (cumFoiV m y g τ - cumFoiU m y g τ)
    have hc_fn : ∀ z : ℝ → ι → Mass, m.Solves u z →
        ContinuousOn (fun τ => Real.exp (cumFoiV m z g τ - cumFoiU m z g τ)) (uIcc 0 s) :=
      fun z hz => by
        rw [uIcc_of_le hs.1]
        exact Real.continuous_exp.comp_continuousOn
          ((balance_continuousOn hs.1 (cumFoiV_balance hm hz g)).sub
            (balance_continuousOn hs.1 (cumFoiU_balance hm hz g)))
    have hint_Ix : IntervalIntegrable
        (fun τ => u g τ * Real.exp (cumFoiV m x g τ - cumFoiU m x g τ)) volume 0 s :=
      (hu.integrable g).intervalIntegrable.mul_continuousOn (hc_fn x hx)
    have hint_Iy : IntervalIntegrable
        (fun τ => u g τ * Real.exp (cumFoiV m y g τ - cumFoiU m y g τ)) volume 0 s :=
      (hu.integrable g).intervalIntegrable.mul_continuousOn (hc_fn y hy)
    have hIy_bd : |Iy| ≤ K * T := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := K)
        (f := fun τ => u g τ * Real.exp (cumFoiV m y g τ - cumFoiU m y g τ))
        (a := 0) (b := s) fun τ hτ => by
          rw [uIoc_of_le hs.1] at hτ
          have hexp_le : Real.exp (cumFoiV m y g τ - cumFoiU m y g τ) ≤ 1 := by
            rw [Real.exp_le_one_iff, sub_nonpos]; exact hΛV_le_U y hy τ hτ.1.le
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc
            |u g τ| * Real.exp (cumFoiV m y g τ - cumFoiU m y g τ) ≤ K * 1 :=
              mul_le_mul (hu_bd g τ) hexp_le (Real.exp_pos _).le hK_nn
            _ = K := mul_one K
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_left hs.2 hK_nn)
    have hI_diff : |Ix - Iy| ≤ 2 * K * T * B * ∫ τ in (0 : ℝ)..s, Δ τ := by
      dsimp only [Ix, Iy]
      rw [← intervalIntegral.integral_sub hint_Ix hint_Iy]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := K * (2 * B * ∫ r in (0 : ℝ)..s, Δ r))
        (f := fun τ => u g τ * Real.exp (cumFoiV m x g τ - cumFoiU m x g τ) -
          u g τ * Real.exp (cumFoiV m y g τ - cumFoiU m y g τ))
        (a := 0) (b := s) fun τ hτ => by
          rw [uIoc_of_le hs.1] at hτ
          have hd := hcum_diff g τ s hτ.1.le hτ.2 hs.2
          have hexp_d : |Real.exp (cumFoiV m x g τ - cumFoiU m x g τ) -
              Real.exp (cumFoiV m y g τ - cumFoiU m y g τ)| ≤
              2 * B * ∫ r in (0 : ℝ)..s, Δ r := by
            rw [show cumFoiV m x g τ - cumFoiU m x g τ = -(cumFoiU m x g τ - cumFoiV m x g τ)
                by ring,
              show cumFoiV m y g τ - cumFoiU m y g τ = -(cumFoiU m y g τ - cumFoiV m y g τ)
                by ring]
            refine (abs_exp_neg_sub_le (sub_nonneg.mpr (hΛV_le_U x hx τ hτ.1.le))
              (sub_nonneg.mpr (hΛV_le_U y hy τ hτ.1.le))).trans ?_
            rw [show (cumFoiU m x g τ - cumFoiV m x g τ) - (cumFoiU m y g τ - cumFoiV m y g τ) =
              (cumFoiU m x g τ - cumFoiU m y g τ) - (cumFoiV m x g τ - cumFoiV m y g τ) by ring]
            exact (abs_sub _ _).trans (by linarith [hd.1, hd.2])
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
          exact mul_le_mul (hu_bd g τ) hexp_d (abs_nonneg _) hK_nn
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hbd
      calc
        |∫ τ in (0 : ℝ)..s, u g τ * Real.exp (cumFoiV m x g τ - cumFoiU m x g τ) -
            u g τ * Real.exp (cumFoiV m y g τ - cumFoiU m y g τ)|
            ≤ K * (2 * B * ∫ r in (0 : ℝ)..s, Δ r) * s := hbd
        _ ≤ K * (2 * B * ∫ r in (0 : ℝ)..s, Δ r) * T :=
            mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hK_nn (mul_nonneg (by positivity)
              (intervalIntegral.integral_nonneg hs.1 fun r _ => hΔ_nn r)))
        _ = 2 * K * T * B * ∫ r in (0 : ℝ)..s, Δ r := by ring
    have hSv : |(x s g).sv - (y s g).sv| ≤
        (3 * K * T * B + B) * ∫ τ in (0 : ℝ)..s, Δ τ := by
      rw [susceptibleV_formula hm hu hx g hs.1, susceptibleV_formula hm hu hy g hs.1,
        mul_assoc (m.initialS g / m.size g), mul_assoc (m.initialS g / m.size g), ← mul_sub,
        abs_mul]
      change |m.initialS g / m.size g| *
          |Real.exp (-cumFoiV m x g s) * Ix - Real.exp (-cumFoiV m y g s) * Iy| ≤ _
      have hexpV_diff : |Real.exp (-cumFoiV m x g s) - Real.exp (-cumFoiV m y g s)| ≤
          B * ∫ τ in (0 : ℝ)..s, Δ τ :=
        (abs_exp_neg_sub_le (hΛV_nn x hx s hs.1) (hΛV_nn y hy s hs.1)).trans
          (hcum_diff g s s hs.1 le_rfl hs.2).2
      have hexpV_le1 : |Real.exp (-cumFoiV m x g s)| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
        exact hΛV_nn x hx s hs.1
      have hprod : |Real.exp (-cumFoiV m x g s) * Ix - Real.exp (-cumFoiV m y g s) * Iy| ≤
          (3 * K * T * B + B) * ∫ τ in (0 : ℝ)..s, Δ τ := by
        rw [show Real.exp (-cumFoiV m x g s) * Ix - Real.exp (-cumFoiV m y g s) * Iy =
          (Real.exp (-cumFoiV m x g s) - Real.exp (-cumFoiV m y g s)) * Iy +
            Real.exp (-cumFoiV m x g s) * (Ix - Iy) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul hexpV_diff hIy_bd (abs_nonneg _)
          (mul_nonneg hB_nn (intervalIntegral.integral_nonneg hs.1 fun r _ => hΔ_nn r))
        have h2 := mul_le_mul hexpV_le1 hI_diff (abs_nonneg _) zero_le_one
        have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..s, Δ τ :=
          intervalIntegral.integral_nonneg hs.1 fun r _ => hΔ_nn r
        have h3 : B * (∫ τ in (0 : ℝ)..s, Δ τ) * (K * T) +
            1 * (2 * K * T * B * ∫ τ in (0 : ℝ)..s, Δ τ) =
            3 * K * T * B * ∫ τ in (0 : ℝ)..s, Δ τ := by ring
        nlinarith [mul_nonneg hB_nn hint_nn]
      exact (mul_le_mul hratio_bd hprod (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    exact ⟨hS, hSv⟩
  -- Gronwall bound for `Δ` on `Icc 0 T`
  let C_s : ℝ := 3 * K * T * B + B
  have hCs_nn : 0 ≤ C_s := by positivity
  let μmax : ℝ := ∑ g : ι, (m.muU g + m.muV g)
  have hμmax_nn : 0 ≤ μmax := Finset.sum_nonneg fun g _ => by
    have hmuU := (hm.removal g).1
    have hmuV := hmuU.trans_le (hm.removal g).2
    linarith
  let N_card : ℝ := (Fintype.card ι : ℝ)
  let L : ℝ := 2 * N_card * (B + μmax + M₀ * C_s * T)
  have hL_nn : 0 ≤ L := by positivity
  have hgron : ∀ t ∈ Icc 0 T, Δ t ≤ 0 + L * ∫ τ in (0 : ℝ)..t, Δ τ := by
    intro t ht
    have ht_int_prim : IntervalIntegrable (fun s => ∫ r in (0 : ℝ)..s, Δ r) volume 0 t := by
      have hcont : ContinuousOn (fun s => ∫ r in (0 : ℝ)..s, Δ r) (uIcc 0 t) :=
        intervalIntegral.continuousOn_primitive_interval'
          (hΔ_int.mono_set (by
            rw [uIcc_of_le ht.1, uIcc_of_le hT0]; exact Icc_subset_Icc le_rfl ht.2))
          left_mem_uIcc
      exact hcont.intervalIntegrable
    have hprim_mono : ∀ s ∈ Icc 0 t,
        ∫ r in (0 : ℝ)..s, Δ r ≤ ∫ r in (0 : ℝ)..t, Δ r :=
      fun s hs => by
        have h0s := hΔ_int.mono_set
          (by rw [uIcc_of_le hs.1, uIcc_of_le hT0]
              exact Icc_subset_Icc le_rfl (hs.2.trans ht.2))
        have hst := hΔ_int.mono_set
          (by rw [uIcc_of_le hs.2, uIcc_of_le hT0]; exact Icc_subset_Icc hs.1 ht.2)
        have hadd := intervalIntegral.integral_add_adjacent_intervals h0s hst
        have hnn : 0 ≤ ∫ r in s..t, Δ r :=
          intervalIntegral.integral_nonneg hs.2 fun r _ => hΔ_nn r
        linarith
    have hprim_int_le : ∫ s in (0 : ℝ)..t, (∫ r in (0 : ℝ)..s, Δ r) ≤
        T * ∫ r in (0 : ℝ)..t, Δ r := by
      have h1 : ∫ s in (0 : ℝ)..t, (∫ r in (0 : ℝ)..s, Δ r) ≤
          ∫ _ in (0 : ℝ)..t, (∫ r in (0 : ℝ)..t, Δ r) :=
        intervalIntegral.integral_mono_on ht.1 ht_int_prim intervalIntegrable_const hprim_mono
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ht.2
        (intervalIntegral.integral_nonneg ht.1 fun r _ => hΔ_nn r))
    have hi_le : ∀ g : ι, |(x t g).i - (y t g).i| ≤
        (B + μmax + M₀ * C_s * T) * ∫ r in (0 : ℝ)..t, Δ r := fun g => by
      have hxbal := (hx g).2.2.1 t ht.1
      have hybal := (hy g).2.2.1 t ht.1
      have hint_sub : IntervalIntegrable (fun s =>
          (foiU m x g s * (x s g).s - m.muU g * (x s g).i) -
            (foiU m y g s * (y s g).s - m.muU g * (y s g).i)) volume 0 t :=
        hxbal.1.sub hybal.1
      have hint_maj : IntervalIntegrable (fun s =>
          (B + μmax) * Δ s + M₀ * C_s * ∫ r in (0 : ℝ)..s, Δ r) volume 0 t :=
        ((hΔ_int.mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le hT0]
          exact Icc_subset_Icc le_rfl ht.2)).const_mul (B + μmax)).add
          (ht_int_prim.const_mul _)
      have hμ_g : m.muU g ≤ μmax := by
        have hsum_le : m.muU g + m.muV g ≤ μmax := Finset.single_le_sum (fun j _ =>
          add_nonneg (hm.removal j).1.le ((hm.removal j).1.le.trans (hm.removal j).2))
          (Finset.mem_univ g)
        linarith [(hm.removal g).1, (hm.removal g).2]
      have hΔ_g : |(x t g).i - (y t g).i| ≤ ∫ s in (0 : ℝ)..t,
          ((B + μmax) * Δ s + M₀ * C_s * ∫ r in (0 : ℝ)..s, Δ r) := by
        dsimp only at hxbal hybal
        rw [hxbal.2, hybal.2, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub hxbal.1 hybal.1]
        refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
        refine intervalIntegral.integral_mono_on ht.1 hint_sub.abs hint_maj fun s hs => ?_
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have hs_x_bd : |(x s g).s| ≤ 1 := by
          rw [abs_of_nonneg ((hx g).1 s hs.1).1]
          exact (mass_le_size hm hx g hs.1).1.trans (model_size_le_one hm g)
        change |(foiU m x g s * (x s g).s - m.muU g * (x s g).i) -
            (foiU m y g s * (y s g).s - m.muU g * (y s g).i)| ≤ _
        rw [show (foiU m x g s * (x s g).s - m.muU g * (x s g).i) -
            (foiU m y g s * (y s g).s - m.muU g * (y s g).i) =
            (foiU m x g s - foiU m y g s) * (x s g).s +
              foiU m y g s * ((x s g).s - (y s g).s) -
              m.muU g * ((x s g).i - (y s g).i) by ring]
        calc
          |(foiU m x g s - foiU m y g s) * (x s g).s +
              foiU m y g s * ((x s g).s - (y s g).s) -
              m.muU g * ((x s g).i - (y s g).i)|
              ≤ |(foiU m x g s - foiU m y g s) * (x s g).s| +
                  |foiU m y g s * ((x s g).s - (y s g).s)| +
                  |m.muU g * ((x s g).i - (y s g).i)| :=
                (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ B * Δ s + M₀ * C_s * (∫ r in (0 : ℝ)..s, Δ r) + μmax * Δ s := by
                refine add_le_add (add_le_add ?_ ?_) ?_
                · rw [abs_mul]
                  exact (mul_le_mul (hfoi_diff g s).1 hs_x_bd (abs_nonneg _)
                    (mul_nonneg hB_nn (hΔ_nn s))).trans (by rw [mul_one])
                · rw [abs_mul]
                  have hf := ((hfoiy g s hs.1).1).trans (le_max_right Mx My)
                  have hS := (hS_diff g s hsT).1
                  have hCs_ge : B ≤ C_s := by
                    have h1 : 0 ≤ 3 * K * T * B := by positivity
                    dsimp only [C_s]; linarith
                  exact (mul_le_mul hf (hS.trans (mul_le_mul_of_nonneg_right hCs_ge
                    (intervalIntegral.integral_nonneg hs.1 fun r _ => hΔ_nn r)))
                    (abs_nonneg _) hM₀_nn).trans (by rw [mul_assoc])
                · rw [abs_mul, abs_of_nonneg (hm.removal g).1.le]
                  have hi_le_Δ : |(x s g).i - (y s g).i| ≤ Δ s :=
                    (le_add_of_nonneg_right (abs_nonneg ((x s g).iv - (y s g).iv))).trans
                      (Finset.single_le_sum
                        (f := fun j => |(x s j).i - (y s j).i| + |(x s j).iv - (y s j).iv|)
                        (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
                        (Finset.mem_univ g))
                  exact mul_le_mul hμ_g hi_le_Δ (abs_nonneg _) hμmax_nn
          _ = (B + μmax) * Δ s + M₀ * C_s * ∫ r in (0 : ℝ)..s, Δ r := by ring
      rw [intervalIntegral.integral_add
        ((hΔ_int.mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le hT0]
          exact Icc_subset_Icc le_rfl ht.2)).const_mul (B + μmax))
        (ht_int_prim.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hΔ_g
      calc
        |(x t g).i - (y t g).i|
            ≤ (B + μmax) * (∫ r in (0 : ℝ)..t, Δ r) +
                M₀ * C_s * ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, Δ r := hΔ_g
        _ ≤ (B + μmax) * (∫ r in (0 : ℝ)..t, Δ r) +
              M₀ * C_s * (T * ∫ r in (0 : ℝ)..t, Δ r) :=
            add_le_add le_rfl
              (mul_le_mul_of_nonneg_left hprim_int_le (mul_nonneg hM₀_nn hCs_nn))
        _ = (B + μmax + M₀ * C_s * T) * ∫ r in (0 : ℝ)..t, Δ r := by ring
    have hiv_le : ∀ g : ι, |(x t g).iv - (y t g).iv| ≤
        (B + μmax + M₀ * C_s * T) * ∫ r in (0 : ℝ)..t, Δ r := fun g => by
      have hxbal := (hx g).2.2.2.2.2.1 t ht.1
      have hybal := (hy g).2.2.2.2.2.1 t ht.1
      have hint_sub : IntervalIntegrable (fun s =>
          (foiV m x g s * (x s g).sv - m.muV g * (x s g).iv) -
            (foiV m y g s * (y s g).sv - m.muV g * (y s g).iv)) volume 0 t :=
        hxbal.1.sub hybal.1
      have hint_maj : IntervalIntegrable (fun s =>
          (B + μmax) * Δ s + M₀ * C_s * ∫ r in (0 : ℝ)..s, Δ r) volume 0 t :=
        ((hΔ_int.mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le hT0]
          exact Icc_subset_Icc le_rfl ht.2)).const_mul (B + μmax)).add
          (ht_int_prim.const_mul _)
      have hμ_g : m.muV g ≤ μmax := by
        have hsum_le : m.muU g + m.muV g ≤ μmax := Finset.single_le_sum (fun j _ =>
          add_nonneg (hm.removal j).1.le ((hm.removal j).1.le.trans (hm.removal j).2))
          (Finset.mem_univ g)
        linarith [(hm.removal g).1, (hm.removal g).2]
      have hΔ_g : |(x t g).iv - (y t g).iv| ≤ ∫ s in (0 : ℝ)..t,
          ((B + μmax) * Δ s + M₀ * C_s * ∫ r in (0 : ℝ)..s, Δ r) := by
        dsimp only at hxbal hybal
        rw [hxbal.2, hybal.2, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub hxbal.1 hybal.1]
        refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
        refine intervalIntegral.integral_mono_on ht.1 hint_sub.abs hint_maj fun s hs => ?_
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have hsv_x_bd : |(x s g).sv| ≤ 1 := by
          rw [abs_of_nonneg ((hx g).1 s hs.1).2.2.2.1]
          exact (mass_le_size hm hx g hs.1).2.2.2.1.trans (model_size_le_one hm g)
        change |(foiV m x g s * (x s g).sv - m.muV g * (x s g).iv) -
            (foiV m y g s * (y s g).sv - m.muV g * (y s g).iv)| ≤ _
        rw [show (foiV m x g s * (x s g).sv - m.muV g * (x s g).iv) -
            (foiV m y g s * (y s g).sv - m.muV g * (y s g).iv) =
            (foiV m x g s - foiV m y g s) * (x s g).sv +
              foiV m y g s * ((x s g).sv - (y s g).sv) -
              m.muV g * ((x s g).iv - (y s g).iv) by ring]
        calc
          |(foiV m x g s - foiV m y g s) * (x s g).sv +
              foiV m y g s * ((x s g).sv - (y s g).sv) -
              m.muV g * ((x s g).iv - (y s g).iv)|
              ≤ |(foiV m x g s - foiV m y g s) * (x s g).sv| +
                  |foiV m y g s * ((x s g).sv - (y s g).sv)| +
                  |m.muV g * ((x s g).iv - (y s g).iv)| :=
                (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ B * Δ s + M₀ * C_s * (∫ r in (0 : ℝ)..s, Δ r) + μmax * Δ s := by
                refine add_le_add (add_le_add ?_ ?_) ?_
                · rw [abs_mul]
                  exact (mul_le_mul (hfoi_diff g s).2 hsv_x_bd (abs_nonneg _)
                    (mul_nonneg hB_nn (hΔ_nn s))).trans (by rw [mul_one])
                · rw [abs_mul]
                  have hf := ((hfoiy g s hs.1).2).trans (le_max_right Mx My)
                  refine (mul_le_mul hf (hS_diff g s hsT).2
                    (abs_nonneg _) hM₀_nn).trans ?_
                  dsimp only [M₀, C_s]
                  exact le_of_eq (by ring)
                · rw [abs_mul, abs_of_nonneg ((hm.removal g).1.le.trans (hm.removal g).2)]
                  have hiv_le_Δ : |(x s g).iv - (y s g).iv| ≤ Δ s :=
                    (le_add_of_nonneg_left (abs_nonneg ((x s g).i - (y s g).i))).trans
                      (Finset.single_le_sum
                        (f := fun j => |(x s j).i - (y s j).i| + |(x s j).iv - (y s j).iv|)
                        (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
                        (Finset.mem_univ g))
                  exact mul_le_mul hμ_g hiv_le_Δ (abs_nonneg _) hμmax_nn
          _ = (B + μmax) * Δ s + M₀ * C_s * ∫ r in (0 : ℝ)..s, Δ r := by ring
      rw [intervalIntegral.integral_add
        ((hΔ_int.mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le hT0]
          exact Icc_subset_Icc le_rfl ht.2)).const_mul (B + μmax))
        (ht_int_prim.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hΔ_g
      calc
        |(x t g).iv - (y t g).iv|
            ≤ (B + μmax) * (∫ r in (0 : ℝ)..t, Δ r) +
                M₀ * C_s * ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, Δ r := hΔ_g
        _ ≤ (B + μmax) * (∫ r in (0 : ℝ)..t, Δ r) +
              M₀ * C_s * (T * ∫ r in (0 : ℝ)..t, Δ r) :=
            add_le_add le_rfl
              (mul_le_mul_of_nonneg_left hprim_int_le (mul_nonneg hM₀_nn hCs_nn))
        _ = (B + μmax + M₀ * C_s * T) * ∫ r in (0 : ℝ)..t, Δ r := by ring
    calc
      Δ t ≤ ∑ _g : ι, (2 * ((B + μmax + M₀ * C_s * T) * ∫ r in (0 : ℝ)..t, Δ r)) :=
            Finset.sum_le_sum fun g _ => by linarith [hi_le g, hiv_le g]
      _ = 0 + L * ∫ r in (0 : ℝ)..t, Δ r := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            dsimp only [N_card, L]
            ring
  have hΔ_zero : ∀ t ∈ Icc 0 T, Δ t = 0 := fun t ht => by
    have hle := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral hL_nn
      hΔ_cont.integrableOn_Icc (fun s _ => hΔ_nn s) hgron t ht
    rw [zero_mul] at hle
    exact le_antisymm hle (hΔ_nn t)
  have hi_eq : ∀ g, ∀ s ∈ Icc 0 T, (x s g).i = (y s g).i ∧ (x s g).iv = (y s g).iv := by
    intro g s hs
    have hsum := hΔ_zero s hs
    have hterm : |(x s g).i - (y s g).i| + |(x s g).iv - (y s g).iv| = 0 := by
      have h1 := Finset.single_le_sum (fun j _ => add_nonneg
        (abs_nonneg ((x s j).i - (y s j).i)) (abs_nonneg ((x s j).iv - (y s j).iv)))
        (Finset.mem_univ g)
      linarith [abs_nonneg ((x s g).i - (y s g).i), abs_nonneg ((x s g).iv - (y s g).iv)]
    have hi0 : |(x s g).i - (y s g).i| = 0 :=
      le_antisymm (by linarith [abs_nonneg ((x s g).iv - (y s g).iv)]) (abs_nonneg _)
    have hiv0 : |(x s g).iv - (y s g).iv| = 0 :=
      le_antisymm (by linarith [abs_nonneg ((x s g).i - (y s g).i)]) (abs_nonneg _)
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hi0), sub_eq_zero.mp (abs_eq_zero.mp hiv0)⟩
  funext g
  have hS_int_zero : ∫ τ in (0 : ℝ)..T, Δ τ = 0 := by
    rw [show ∫ τ in (0 : ℝ)..T, Δ τ = ∫ τ in (0 : ℝ)..T, (0 : ℝ) from
      intervalIntegral.integral_congr fun τ hτ => hΔ_zero τ (by rwa [uIcc_of_le hT0] at hτ)]
    exact intervalIntegral.integral_zero
  have hST := hS_diff g T ⟨hT0, le_rfl⟩
  rw [hS_int_zero, mul_zero, mul_zero] at hST
  have hS_eq : (x T g).s = (y T g).s :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hST.1)
  have hSv_eq : (x T g).sv = (y T g).sv :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hST.2)
  have hR_eq : (x T g).r = (y T g).r := by
    have hxbal := (hx g).2.2.2.1 T hT0
    have hybal := (hy g).2.2.2.1 T hT0
    dsimp only at hxbal hybal
    rw [hxbal.2, hybal.2, zero_add, zero_add]
    exact intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hT0] at hs; rw [(hi_eq g s hs).1]
  have hRv_eq : (x T g).rv = (y T g).rv := by
    have hxbal := (hx g).2.2.2.2.2.2 T hT0
    have hybal := (hy g).2.2.2.2.2.2 T hT0
    dsimp only at hxbal hybal
    rw [hxbal.2, hybal.2, zero_add, zero_add]
    exact intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hT0] at hs; rw [(hi_eq g s hs).2]
  have hiT := hi_eq g T ⟨hT0, le_rfl⟩
  cases hxg : x T g
  cases hyg : y T g
  simp only [hxg, hyg] at hS_eq hR_eq hSv_eq hRv_eq hiT
  simp [hS_eq, hiT.1, hR_eq, hSv_eq, hiT.2, hRv_eq]

/-- Barbalat's lemma for a nonnegative globally Lipschitz function on `[0, ∞)` whose integral
converges as `t → ∞`. -/
private lemma tendsto_zero_of_lipschitz_of_integral_tendsto {f F : ℝ → ℝ} {L c : ℝ}
    (hL : 0 < L)
    (hnn : ∀ t ≥ 0, 0 ≤ f t)
    (hlip : ∀ s ≥ 0, ∀ t ≥ 0, |f t - f s| ≤ L * |t - s|)
    (hbal : Balance F f 0) (hlim : Tendsto F atTop (𝓝 c)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * L)
  have hδ : 0 < δ := by positivity
  have hdiff : Tendsto (fun t => F (t + δ) - F t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => F (t + δ)) atTop (𝓝 c) :=
      hlim.comp (tendsto_id.atTop_add tendsto_const_nhds)
    simpa [sub_self] using h1.sub hlim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdiff) (ε * δ / 2) (by positivity)
  refine ⟨max N 0, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_right N 0) ht
  have htN : N ≤ t := le_trans (le_max_left N 0) ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn t ht0)]
  by_contra hge
  have hft : ε ≤ f t := not_lt.mp hge
  have hlow : ∀ s ∈ Icc t (t + δ), ε / 2 ≤ f s := fun s hs => by
    have hst : |f s - f t| ≤ L * |s - t| := hlip t ht0 s (ht0.trans hs.1)
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at hst
    have hsd : L * (s - t) ≤ ε / 2 := by
      have : s - t ≤ δ := by linarith [hs.2]
      calc
        L * (s - t) ≤ L * δ := mul_le_mul_of_nonneg_left this hL.le
        _ = ε / 2 := by dsimp only [δ]; field_simp
    have hsub := (abs_le.mp hst).1
    linarith
  have hint_ge : ε * δ / 2 ≤ F (t + δ) - F t := by
    rw [balance_sub ht0 (by linarith) hbal]
    have hint_f : IntervalIntegrable f volume t (t + δ) :=
      ((hbal t ht0).1).symm.trans (hbal (t + δ) (by linarith)).1
    have hmono := intervalIntegral.integral_mono_on (a := t) (b := t + δ) (by linarith)
      intervalIntegrable_const hint_f hlow
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hsmall := hN t htN
  rw [Real.dist_eq, sub_zero] at hsmall
  have hlt := (abs_lt.mp hsmall).2
  linarith

private lemma infected_tendsto_zero {m : Model ι} (hm : m.Valid) {P : Program ι}
    (hP : Admissible m P) (g : ι) :
    Tendsto (fun t => (P.path t g).i) atTop (𝓝 0) ∧
    Tendsto (fun t => (P.path t g).iv) atTop (𝓝 0) := by
  obtain ⟨M, hM, hfoi⟩ := foi_bound hm hP.solves
  have hmuU : 0 < m.muU g := (hm.removal g).1
  have hmuV : 0 < m.muV g := lt_of_lt_of_le hmuU (hm.removal g).2
  have hsz_le := model_size_le_one hm g
  constructor
  · have hL : 0 < M + m.muU g + 1 := by linarith
    refine tendsto_zero_of_lipschitz_of_integral_tendsto
      (F := fun t => (P.path t g).r / m.muU g) (c := P.removed g / m.muU g) hL
      (fun t ht => ((hP.solves g).1 t ht).2.1) ?_ ?_
      ((hP.limitU g).div_const (m.muU g))
    · intro s hs t ht
      have hbal := (hP.solves g).2.2.1
      rw [balance_sub hs ht hbal]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M + m.muU g + 1)
        (f := fun τ => foiU m P.path g τ * (P.path τ g).s - m.muU g * (P.path τ g).i)
        (a := s) (b := t) fun τ hτ => by
          have hτ0 : 0 ≤ τ := by
            rcases mem_uIoc.mp hτ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
          have hnn := (hP.solves g).1 τ hτ0
          have hle := mass_le_size hm hP.solves g hτ0
          have h1 : |foiU m P.path g τ * (P.path τ g).s| ≤ M := by
            rw [abs_mul, abs_of_nonneg hnn.1]
            exact (mul_le_mul (hfoi g τ hτ0).1 (hle.1.trans hsz_le) hnn.1 hM).trans_eq (mul_one M)
          have h2 : |m.muU g * (P.path τ g).i| ≤ m.muU g := by
            rw [abs_mul, abs_of_pos hmuU, abs_of_nonneg hnn.2.1]
            nlinarith [hle.2.1, hsz_le]
          rw [Real.norm_eq_abs]
          exact (abs_sub _ _).trans (by linarith)
      simpa only [Real.norm_eq_abs, foiU] using hbd
    · intro t ht
      obtain ⟨hint, heq⟩ := (hP.solves g).2.2.2.1 t ht
      dsimp only at heq
      have hi_int : IntervalIntegrable (fun s => (P.path s g).i) volume 0 t := by
        have h := hint.const_mul (m.muU g)⁻¹
        simpa [inv_mul_cancel_left₀ hmuU.ne'] using h
      refine ⟨hi_int, ?_⟩
      dsimp only
      rw [zero_add, heq, zero_add, intervalIntegral.integral_const_mul]
      field_simp [hmuU.ne']
  · have hL : 0 < M + m.muV g + 1 := by linarith
    refine tendsto_zero_of_lipschitz_of_integral_tendsto
      (F := fun t => (P.path t g).rv / m.muV g) (c := P.removedV g / m.muV g) hL
      (fun t ht => ((hP.solves g).1 t ht).2.2.2.2.1) ?_ ?_
      ((hP.limitV g).div_const (m.muV g))
    · intro s hs t ht
      have hbal := (hP.solves g).2.2.2.2.2.1
      rw [balance_sub hs ht hbal]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M + m.muV g + 1)
        (f := fun τ => foiV m P.path g τ * (P.path τ g).sv - m.muV g * (P.path τ g).iv)
        (a := s) (b := t) fun τ hτ => by
          have hτ0 : 0 ≤ τ := by
            rcases mem_uIoc.mp hτ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
          have hnn := (hP.solves g).1 τ hτ0
          have hle := mass_le_size hm hP.solves g hτ0
          have h1 : |foiV m P.path g τ * (P.path τ g).sv| ≤ M := by
            rw [abs_mul, abs_of_nonneg hnn.2.2.2.1]
            exact (mul_le_mul (hfoi g τ hτ0).2 (hle.2.2.2.1.trans hsz_le)
              hnn.2.2.2.1 hM).trans_eq (mul_one M)
          have h2 : |m.muV g * (P.path τ g).iv| ≤ m.muV g := by
            rw [abs_mul, abs_of_pos hmuV, abs_of_nonneg hnn.2.2.2.2.1]
            nlinarith [hle.2.2.2.2.1, hsz_le]
          rw [Real.norm_eq_abs]
          exact (abs_sub _ _).trans (by linarith)
      simpa only [Real.norm_eq_abs, foiV] using hbd
    · intro t ht
      obtain ⟨hint, heq⟩ := (hP.solves g).2.2.2.2.2.2 t ht
      dsimp only at heq
      have hiv_int : IntervalIntegrable (fun s => (P.path s g).iv) volume 0 t := by
        have h := hint.const_mul (m.muV g)⁻¹
        simpa [inv_mul_cancel_left₀ hmuV.ne'] using h
      refine ⟨hiv_int, ?_⟩
      dsimp only
      rw [zero_add, heq, zero_add, intervalIntegral.integral_const_mul]
      field_simp [hmuV.ne']

end SolutionStructure

/-! ### Section 2: Monotone Bielecki contraction and Theorem 1 (`burden_le_of_dominates`) -/

section Theorem1

private noncomputable def solZ (m : Model ι) (P : Program ι) (g : ι) (s t : ℝ) : ℝ :=
  (P.path t g).r / m.muU g + (P.path s g).rv / m.muV g

private noncomputable def lamUOfZ (m : Model ι) (Z : ι → ℝ → ℝ → ℝ) (g : ι) (r : ℝ) : ℝ :=
  ∑ j : ι, ((m.betaUU g j - m.betaUV g j) * Z j 0 r + m.betaUV g j * Z j r r)

private noncomputable def expArgOfZ (m : Model ι) (Z : ι → ℝ → ℝ → ℝ) (g : ι) (τ r₁ : ℝ) : ℝ :=
  ∑ j : ι,
    if m.betaUV g j - m.betaVV g j ≤ m.betaUU g j - m.betaVU g j then
      ((m.betaUU g j - m.betaVU g j) - (m.betaUV g j - m.betaVV g j)) * Z j 0 τ +
        (m.betaUV g j - m.betaVV g j) * Z j τ τ +
        (m.betaVU g j - m.betaVV g j) * Z j 0 r₁ +
        m.betaVV g j * Z j r₁ r₁
    else
      ((m.betaUV g j - m.betaVV g j) - (m.betaUU g j - m.betaVU g j)) * Z j τ r₁ +
        (m.betaUU g j - m.betaVU g j) * Z j τ τ +
        (m.betaUU g j - m.betaUV g j) * Z j 0 r₁ +
        m.betaVV g j * Z j r₁ r₁

private noncomputable def cOp (m : Model ι) (u : ι → ℝ → ℝ) (Z : ι → ℝ → ℝ → ℝ)
    (g : ι) (r₁ r₂ : ℝ) : ℝ :=
  m.initialS g - (m.initialS g / m.size g) *
    ((m.size g - doses (u g) r₂) * Real.exp (-lamUOfZ m Z g r₂) +
      (∫ τ in r₁..r₂, u g τ * Real.exp (-lamUOfZ m Z g τ)) +
      (∫ τ in (0 : ℝ)..r₁, u g τ * Real.exp (-expArgOfZ m Z g τ r₁)))

private noncomputable def psiOp (m : Model ι) (u : ι → ℝ → ℝ) (Z : ι → ℝ → ℝ → ℝ)
    (g : ι) (s t : ℝ) : ℝ :=
  (∫ v in (0 : ℝ)..t, Real.exp (-m.muU g * v) * m.initialI g) +
  (∫ v in s..t, Real.exp (-m.muU g * v) * cOp m u Z g 0 (t - v)) +
  (∫ v in (0 : ℝ)..s,
    (Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v)) * cOp m u Z g 0 (t - v)) +
  (∫ v in (0 : ℝ)..s, Real.exp (-m.muV g * v) * cOp m u Z g (s - v) (t - v))

private lemma lamUOfZ_solZ {m : Model ι} {P : Program ι} (hP : Admissible m P) (g : ι) (r : ℝ) :
    lamUOfZ m (solZ m P) g r = cumFoiU m P.path g r := by
  unfold lamUOfZ solZ cumFoiU
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrv0 : (P.path 0 j).rv = 0 := by simpa using ((hP.solves j).2.2.2.2.2.2 0 le_rfl).2
  rw [hrv0, zero_div, add_zero]
  ring

private lemma expArgOfZ_solZ {m : Model ι} {P : Program ι} (hP : Admissible m P) (g : ι)
    (τ r₁ : ℝ) :
    expArgOfZ m (solZ m P) g τ r₁ =
      cumFoiU m P.path g τ + cumFoiV m P.path g r₁ - cumFoiV m P.path g τ := by
  unfold expArgOfZ solZ cumFoiU cumFoiV
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrv0 : (P.path 0 j).rv = 0 := by simpa using ((hP.solves j).2.2.2.2.2.2 0 le_rfl).2
  rw [hrv0, zero_div, add_zero]
  split_ifs <;> ring

private lemma lamUOfZ_mono {m : Model ι} (hm : m.Valid) {Z₁ Z₂ : ι → ℝ → ℝ → ℝ} {T : ℝ}
    (hle : ∀ j a b, 0 ≤ a → a ≤ b → b ≤ T → Z₁ j a b ≤ Z₂ j a b)
    (g : ι) {r : ℝ} (hr0 : 0 ≤ r) (hrT : r ≤ T) :
    lamUOfZ m Z₁ g r ≤ lamUOfZ m Z₂ g r := by
  unfold lamUOfZ
  refine Finset.sum_le_sum fun j _ => ?_
  have hp := hm.protection g j
  have huv : 0 ≤ m.betaUV g j := hp.1.trans hp.2.1
  have h1 : 0 ≤ m.betaUU g j - m.betaUV g j := sub_nonneg.mpr hp.2.2.2.1
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hle j 0 r le_rfl hr0 hrT) h1)
    (mul_le_mul_of_nonneg_left (hle j r r hr0 le_rfl hrT) huv)

private lemma expArgOfZ_mono {m : Model ι} (hm : m.Valid) {Z₁ Z₂ : ι → ℝ → ℝ → ℝ} {T : ℝ}
    (hle : ∀ j a b, 0 ≤ a → a ≤ b → b ≤ T → Z₁ j a b ≤ Z₂ j a b)
    (g : ι) {τ r₁ : ℝ} (hτ0 : 0 ≤ τ) (hτr : τ ≤ r₁) (hrT : r₁ ≤ T) :
    expArgOfZ m Z₁ g τ r₁ ≤ expArgOfZ m Z₂ g τ r₁ := by
  unfold expArgOfZ
  refine Finset.sum_le_sum fun j _ => ?_
  have hp := hm.protection g j
  have hvv : 0 ≤ m.betaVV g j := hp.1
  have huv_vv : 0 ≤ m.betaUV g j - m.betaVV g j := sub_nonneg.mpr hp.2.1
  have hvu_vv : 0 ≤ m.betaVU g j - m.betaVV g j := sub_nonneg.mpr hp.2.2.1
  have huu_uv : 0 ≤ m.betaUU g j - m.betaUV g j := sub_nonneg.mpr hp.2.2.2.1
  have huu_vu : 0 ≤ m.betaUU g j - m.betaVU g j := sub_nonneg.mpr hp.2.2.2.2
  have h1 := hle j 0 τ le_rfl hτ0 (hτr.trans hrT)
  have h2 := hle j τ τ hτ0 le_rfl (hτr.trans hrT)
  have h3 := hle j 0 r₁ le_rfl (hτ0.trans hτr) hrT
  have h4 := hle j r₁ r₁ (hτ0.trans hτr) le_rfl hrT
  have h5 := hle j τ r₁ hτ0 hτr hrT
  split_ifs with h
  · have hd : 0 ≤ (m.betaUU g j - m.betaVU g j) - (m.betaUV g j - m.betaVV g j) :=
      sub_nonneg.mpr h
    nlinarith
  · have hd : 0 ≤ (m.betaUV g j - m.betaVV g j) - (m.betaUU g j - m.betaVU g j) :=
      sub_nonneg.mpr (le_of_not_ge h)
    nlinarith

private lemma lamUOfZ_nonneg {m : Model ι} (hm : m.Valid) {Z : ι → ℝ → ℝ → ℝ} {T : ℝ}
    (hnn : ∀ j a b, 0 ≤ a → a ≤ b → b ≤ T → 0 ≤ Z j a b)
    (g : ι) {r : ℝ} (hr0 : 0 ≤ r) (hrT : r ≤ T) :
    0 ≤ lamUOfZ m Z g r := by
  have h0 : lamUOfZ m (fun _ _ _ => 0) g r = 0 := by simp [lamUOfZ]
  rw [← h0]
  exact lamUOfZ_mono hm hnn g hr0 hrT

private lemma expArgOfZ_nonneg {m : Model ι} (hm : m.Valid) {Z : ι → ℝ → ℝ → ℝ} {T : ℝ}
    (hnn : ∀ j a b, 0 ≤ a → a ≤ b → b ≤ T → 0 ≤ Z j a b)
    (g : ι) {τ r₁ : ℝ} (hτ0 : 0 ≤ τ) (hτr : τ ≤ r₁) (hrT : r₁ ≤ T) :
    0 ≤ expArgOfZ m Z g τ r₁ := by
  have h0 : expArgOfZ m (fun _ _ _ => 0) g τ r₁ = 0 := by simp [expArgOfZ]
  rw [← h0]
  exact expArgOfZ_mono hm hnn g hτ0 hτr hrT

/-- `cOp m P.rate (solZ m P) g r₁ r₂` equals the cumulative infections
`∫_0^{r₂} a_g + ∫_0^{r₁} b_g = (I_g(r₂) + R_g(r₂) - I_{0,g}) + (Iᵛ_g(r₁) + Rᵛ_g(r₁))`. -/
private lemma cOp_solZ_eq {m : Model ι} (hm : m.Valid) {P : Program ι} (hP : Admissible m P)
    (g : ι) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) :
    cOp m P.rate (solZ m P) g r₁ r₂ =
      ((P.path r₂ g).i + (P.path r₂ g).r - m.initialI g) +
        ((P.path r₁ g).iv + (P.path r₁ g).rv) := by
  have hr₂ : 0 ≤ r₂ := hr₁.trans hr₁₂
  have hS := ((hP.solves g).2.1 r₂ hr₂).2
  have hI := ((hP.solves g).2.2.1 r₂ hr₂).2
  have hR := ((hP.solves g).2.2.2.1 r₂ hr₂).2
  have hSv := ((hP.solves g).2.2.2.2.1 r₁ hr₁).2
  have hIv := ((hP.solves g).2.2.2.2.2.1 r₁ hr₁).2
  have hRv := ((hP.solves g).2.2.2.2.2.2 r₁ hr₁).2
  dsimp only at hS hI hR hSv hIv hRv
  have ha_int1 := ((hP.solves g).2.1 r₂ hr₂).1
  have ha_int2 := ((hP.solves g).2.2.1 r₂ hr₂).1
  have ha_int3 := ((hP.solves g).2.2.2.1 r₂ hr₂).1
  have hb_int1 := ((hP.solves g).2.2.2.2.1 r₁ hr₁).1
  have hb_int2 := ((hP.solves g).2.2.2.2.2.1 r₁ hr₁).1
  have hb_int3 := ((hP.solves g).2.2.2.2.2.2 r₁ hr₁).1
  -- Sum `S(r₂) + I(r₂) + R(r₂) = S₀ + I₀ - ∫_0^{r₂} v`
  have hsumU : (P.path r₂ g).s + (P.path r₂ g).i + (P.path r₂ g).r =
      m.initialS g + m.initialI g -
        ∫ τ in (0 : ℝ)..r₂,
          susceptibleDoses (P.rate g τ) (P.path τ g).s (m.size g - doses (P.rate g) τ) := by
    have hadd : (∫ τ in (0 : ℝ)..r₂,
        (-(foiU m P.path g τ * (P.path τ g).s) -
          susceptibleDoses (P.rate g τ) (P.path τ g).s (m.size g - doses (P.rate g) τ))) +
      (∫ τ in (0 : ℝ)..r₂, foiU m P.path g τ * (P.path τ g).s - m.muU g * (P.path τ g).i) +
      (∫ τ in (0 : ℝ)..r₂, m.muU g * (P.path τ g).i) =
      -(∫ τ in (0 : ℝ)..r₂,
        susceptibleDoses (P.rate g τ) (P.path τ g).s (m.size g - doses (P.rate g) τ)) := by
      unfold foiU
      rw [← intervalIntegral.integral_add ha_int1 ha_int2,
        ← intervalIntegral.integral_add (ha_int1.add ha_int2) ha_int3,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun τ _ => by ring
    rw [hS, hI, hR]
    unfold foiU at hadd
    linarith
  -- Sum `Sv(r₁) + Iv(r₁) + Rv(r₁) = ∫_0^{r₁} v`
  have hsumV : (P.path r₁ g).sv + (P.path r₁ g).iv + (P.path r₁ g).rv =
      ∫ τ in (0 : ℝ)..r₁,
        susceptibleDoses (P.rate g τ) (P.path τ g).s (m.size g - doses (P.rate g) τ) := by
    have hadd : (∫ τ in (0 : ℝ)..r₁,
        (-(foiV m P.path g τ * (P.path τ g).sv) +
          susceptibleDoses (P.rate g τ) (P.path τ g).s (m.size g - doses (P.rate g) τ))) +
      (∫ τ in (0 : ℝ)..r₁, foiV m P.path g τ * (P.path τ g).sv - m.muV g * (P.path τ g).iv) +
      (∫ τ in (0 : ℝ)..r₁, m.muV g * (P.path τ g).iv) =
      ∫ τ in (0 : ℝ)..r₁,
        susceptibleDoses (P.rate g τ) (P.path τ g).s (m.size g - doses (P.rate g) τ) := by
      unfold foiV
      rw [← intervalIntegral.integral_add hb_int1 hb_int2,
        ← intervalIntegral.integral_add (hb_int1.add hb_int2) hb_int3]
      refine intervalIntegral.integral_congr fun τ _ => by ring
    rw [hSv, hIv, hRv]
    unfold foiV at hadd
    linarith
  -- Rewrite the two `v` integrals using `susceptibleDoses_ae_eq`
  have hv_eq : ∀ r : ℝ, 0 ≤ r → r ≤ r₂ →
      ∫ τ in (0 : ℝ)..r,
        susceptibleDoses (P.rate g τ) (P.path τ g).s (m.size g - doses (P.rate g) τ) =
      (m.initialS g / m.size g) *
        ∫ τ in (0 : ℝ)..r, P.rate g τ * Real.exp (-cumFoiU m P.path g τ) := by
    intro r hr0 hrr₂
    have hae := susceptibleDoses_ae_eq hm (rateAdmissible hP) hP.solves g hr₂
    rw [ae_restrict_iff' measurableSet_Icc] at hae
    have hcongr : ∫ τ in (0 : ℝ)..r,
        susceptibleDoses (P.rate g τ) (P.path τ g).s (m.size g - doses (P.rate g) τ) =
        ∫ τ in (0 : ℝ)..r,
          (m.initialS g / m.size g) * (P.rate g τ * Real.exp (-cumFoiU m P.path g τ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae] with τ hτ hmem
      rw [uIoc_of_le hr0] at hmem
      rw [hτ ⟨hmem.1.le, hmem.2.trans hrr₂⟩, mul_assoc]
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hv_int_all : IntervalIntegrable
      (fun τ => P.rate g τ * Real.exp (-cumFoiU m P.path g τ)) volume 0 r₂ := by
    have hcont : ContinuousOn (fun τ => Real.exp (-cumFoiU m P.path g τ)) (uIcc 0 r₂) := by
      rw [uIcc_of_le hr₂]
      exact (Real.continuous_exp.comp continuous_neg).comp_continuousOn
        (balance_continuousOn hr₂ (cumFoiU_balance hm hP.solves g))
    exact (hP.integrable g).intervalIntegrable.mul_continuousOn hcont
  have hv_split : (∫ τ in (0 : ℝ)..r₂, P.rate g τ * Real.exp (-cumFoiU m P.path g τ)) -
      (∫ τ in (0 : ℝ)..r₁, P.rate g τ * Real.exp (-cumFoiU m P.path g τ)) =
      ∫ τ in r₁..r₂, P.rate g τ * Real.exp (-cumFoiU m P.path g τ) := by
    have h1 : IntervalIntegrable
        (fun τ => P.rate g τ * Real.exp (-cumFoiU m P.path g τ)) volume 0 r₁ :=
      hv_int_all.mono_set (by rw [uIcc_of_le hr₁, uIcc_of_le hr₂]; exact Icc_subset_Icc le_rfl hr₁₂)
    have h2 : IntervalIntegrable
        (fun τ => P.rate g τ * Real.exp (-cumFoiU m P.path g τ)) volume r₁ r₂ :=
      hv_int_all.mono_set (by rw [uIcc_of_le hr₁₂, uIcc_of_le hr₂]; exact Icc_subset_Icc hr₁ le_rfl)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  have hSv_eq : (P.path r₁ g).sv =
      (m.initialS g / m.size g) *
        ∫ τ in (0 : ℝ)..r₁, P.rate g τ * Real.exp (-expArgOfZ m (solZ m P) g τ r₁) := by
    rw [susceptibleV_formula hm (rateAdmissible hP) hP.solves g hr₁, mul_assoc,
      ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ => ?_
    rw [expArgOfZ_solZ hP g τ r₁]
    rw [show -(cumFoiU m P.path g τ + cumFoiV m P.path g r₁ - cumFoiV m P.path g τ) =
      -cumFoiV m P.path g r₁ + (cumFoiV m P.path g τ - cumFoiU m P.path g τ) by ring,
      Real.exp_add]
    ring
  have hS_eq : (P.path r₂ g).s =
      (m.initialS g / m.size g) *
        ((m.size g - doses (P.rate g) r₂) * Real.exp (-lamUOfZ m (solZ m P) g r₂)) := by
    rw [susceptible_formula hm (rateAdmissible hP) hP.solves g hr₂, lamUOfZ_solZ hP g r₂]
    ring
  have hlam_eq : (∫ τ in r₁..r₂, P.rate g τ * Real.exp (-lamUOfZ m (solZ m P) g τ)) =
      ∫ τ in r₁..r₂, P.rate g τ * Real.exp (-cumFoiU m P.path g τ) :=
    intervalIntegral.integral_congr fun τ _ => by rw [lamUOfZ_solZ hP g τ]
  unfold cOp
  rw [hlam_eq]
  have hv1 := hv_eq r₁ hr₁ hr₁₂
  have hv2 := hv_eq r₂ hr₂ le_rfl
  have hmul_split := congrArg (fun z => (m.initialS g / m.size g) * z) hv_split
  linarith

private lemma continuous_sub_id (c : ℝ) : Continuous (fun v : ℝ => c - v) :=
  continuous_const.sub continuous_id

/-- Fixed-point equation for `solZ m P`: `solZ m P g s t = psiOp m P.rate (solZ m P) g s t`. -/
private lemma solZ_eq_psiOp {m : Model ι} (hm : m.Valid) {P : Program ι} (hP : Admissible m P)
    (g : ι) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    solZ m P g s t = psiOp m P.rate (solZ m P) g s t := by
  have ht : 0 ≤ t := hs.trans hst
  have hmuU : 0 < m.muU g := (hm.removal g).1
  have hmuV : 0 < m.muV g := lt_of_lt_of_le hmuU (hm.removal g).2
  -- First prove `X_g(t) = ∫ v in 0..t, exp(-μ_U v) * (I₀ + A_g(t - v))`
  have hX_eq : (P.path t g).r / m.muU g =
      ∫ v in (0 : ℝ)..t,
        Real.exp (-m.muU g * v) * (m.initialI g + cOp m P.rate (solZ m P) g 0 (t - v)) := by
    let X : ℝ → ℝ := fun r => (P.path r g).r / m.muU g
    have hX_bal : Balance X (fun r => (P.path r g).i) 0 := by
      intro r hr
      obtain ⟨hint, heq⟩ := (hP.solves g).2.2.2.1 r hr
      dsimp only at heq
      have hi : IntervalIntegrable (fun τ => (P.path τ g).i) volume 0 r := by
        have h := hint.const_mul (m.muU g)⁻¹
        simpa [inv_mul_cancel_left₀ hmuU.ne'] using h
      refine ⟨hi, ?_⟩
      dsimp only [X]
      rw [zero_add, heq, zero_add, intervalIntegral.integral_const_mul]
      field_simp [hmuU.ne']
    have hX_ac : AbsolutelyContinuousOnInterval X 0 t :=
      balance_ac ht zero_le_one hX_bal fun r hr => by
        rw [abs_of_nonneg ((hP.solves g).1 r hr.1).2.1]
        exact (mass_le_size hm hP.solves g hr.1).2.1.trans (model_size_le_one hm g)
    have hexp_ac : AbsolutelyContinuousOnInterval (fun r => Real.exp (m.muU g * r)) 0 t := by
      have hlip : LipschitzOnWith (m.muU g).toNNReal (fun r => m.muU g * r) (Icc 0 t) := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro a _ b _
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hmuU.le, ← mul_sub, abs_mul,
          abs_of_pos hmuU]
      exact exp_ac_of_lipschitzOn (B := m.muU g * t) ht hmuU.le hlip
        (fun r hr => mul_le_mul_of_nonneg_left hr.2 hmuU.le)
    let Q : ℝ → ℝ := fun r => Real.exp (m.muU g * r) * X r
    have hQ_ac : AbsolutelyContinuousOnInterval Q 0 t := hexp_ac.fun_mul hX_ac
    have hftc := hQ_ac.integral_deriv_eq_sub
    have hQ0 : Q 0 = 0 := by
      have hr0 : (P.path 0 g).r = 0 := by simpa using ((hP.solves g).2.2.2.1 0 le_rfl).2
      simp [Q, X, hr0]
    rw [hQ0, sub_zero] at hftc
    have hderiv_ae : ∀ᵐ r, r ∈ uIoc 0 t →
        deriv Q r = Real.exp (m.muU g * r) *
          (m.initialI g + cOp m P.rate (solZ m P) g 0 r) := by
      rw [uIoc_of_le ht]
      have ht_ae : ∀ᵐ r : ℝ, r ≠ t := measure_eq_zero_iff_ae_notMem.mp (measure_singleton t)
      have h1 := (ae_restrict_iff' measurableSet_Ioo).mp (balance_ae_hasDerivAt ht hX_bal)
      filter_upwards [h1, ht_ae] with r hdX hne hr
      have hr_ioo : r ∈ Ioo 0 t := ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
      have hd_exp : HasDerivAt (fun τ => Real.exp (m.muU g * τ))
          (Real.exp (m.muU g * r) * m.muU g) r := by
        have h := ((hasDerivAt_id r).const_mul (m.muU g)).exp
        simpa [mul_comm] using h
      have hdQ := hd_exp.fun_mul (hdX hr_ioo)
      rw [hdQ.deriv, cOp_solZ_eq hm hP g le_rfl hr.1.le]
      have hiv0 : (P.path 0 g).iv = 0 := by simpa using ((hP.solves g).2.2.2.2.2.1 0 le_rfl).2
      have hrv0 : (P.path 0 g).rv = 0 := by simpa using ((hP.solves g).2.2.2.2.2.2 0 le_rfl).2
      dsimp only [X]
      rw [hiv0, hrv0]
      field_simp [hmuU.ne']
      ring
    rw [intervalIntegral.integral_congr_ae hderiv_ae] at hftc
    have hmul : X t = Real.exp (-m.muU g * t) * Q t := by
      dsimp only [Q]
      rw [← mul_assoc, ← Real.exp_add, show -m.muU g * t + m.muU g * t = 0 by ring,
        Real.exp_zero, one_mul]
    change X t = _
    rw [hmul, ← hftc, ← intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun r => Real.exp (-m.muU g * t) *
        (Real.exp (m.muU g * r) * (m.initialI g + cOp m P.rate (solZ m P) g 0 r))) t
      (a := (0 : ℝ)) (b := t)
    simp only [sub_zero, sub_self] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 1
    congr 1
    ring
  -- Second prove `Xv_g(s) = ∫ v in 0..s, exp(-μ_V v) * B_g(s - v)`
  have hXv_eq : (P.path s g).rv / m.muV g =
      ∫ v in (0 : ℝ)..s,
        Real.exp (-m.muV g * v) *
          (cOp m P.rate (solZ m P) g (s - v) (t - v) - cOp m P.rate (solZ m P) g 0 (t - v)) := by
    let Xv : ℝ → ℝ := fun r => (P.path r g).rv / m.muV g
    have hXv_bal : Balance Xv (fun r => (P.path r g).iv) 0 := by
      intro r hr
      obtain ⟨hint, heq⟩ := (hP.solves g).2.2.2.2.2.2 r hr
      dsimp only at heq
      have hiv : IntervalIntegrable (fun τ => (P.path τ g).iv) volume 0 r := by
        have h := hint.const_mul (m.muV g)⁻¹
        simpa [inv_mul_cancel_left₀ hmuV.ne'] using h
      refine ⟨hiv, ?_⟩
      dsimp only [Xv]
      rw [zero_add, heq, zero_add, intervalIntegral.integral_const_mul]
      field_simp [hmuV.ne']
    have hXv_ac : AbsolutelyContinuousOnInterval Xv 0 s :=
      balance_ac hs zero_le_one hXv_bal fun r hr => by
        rw [abs_of_nonneg ((hP.solves g).1 r hr.1).2.2.2.2.1]
        exact (mass_le_size hm hP.solves g hr.1).2.2.2.2.1.trans (model_size_le_one hm g)
    have hexp_ac : AbsolutelyContinuousOnInterval (fun r => Real.exp (m.muV g * r)) 0 s := by
      have hlip : LipschitzOnWith (m.muV g).toNNReal (fun r => m.muV g * r) (Icc 0 s) := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro a _ b _
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hmuV.le, ← mul_sub, abs_mul,
          abs_of_pos hmuV]
      exact exp_ac_of_lipschitzOn (B := m.muV g * s) hs hmuV.le hlip
        (fun r hr => mul_le_mul_of_nonneg_left hr.2 hmuV.le)
    let Q : ℝ → ℝ := fun r => Real.exp (m.muV g * r) * Xv r
    have hQ_ac : AbsolutelyContinuousOnInterval Q 0 s := hexp_ac.fun_mul hXv_ac
    have hftc := hQ_ac.integral_deriv_eq_sub
    have hQ0 : Q 0 = 0 := by
      have hrv0 : (P.path 0 g).rv = 0 := by simpa using ((hP.solves g).2.2.2.2.2.2 0 le_rfl).2
      simp [Q, Xv, hrv0]
    rw [hQ0, sub_zero] at hftc
    have hderiv_ae : ∀ᵐ r, r ∈ uIoc 0 s →
        deriv Q r = Real.exp (m.muV g * r) * ((P.path r g).iv + (P.path r g).rv) := by
      rw [uIoc_of_le hs]
      have hs_ae : ∀ᵐ r : ℝ, r ≠ s := measure_eq_zero_iff_ae_notMem.mp (measure_singleton s)
      have h1 := (ae_restrict_iff' measurableSet_Ioo).mp (balance_ae_hasDerivAt hs hXv_bal)
      filter_upwards [h1, hs_ae] with r hdXv hne hr
      have hr_ioo : r ∈ Ioo 0 s := ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
      have hd_exp : HasDerivAt (fun τ => Real.exp (m.muV g * τ))
          (Real.exp (m.muV g * r) * m.muV g) r := by
        have h := ((hasDerivAt_id r).const_mul (m.muV g)).exp
        simpa [mul_comm] using h
      have hdQ := hd_exp.fun_mul (hdXv hr_ioo)
      rw [hdQ.deriv]
      dsimp only [Xv]
      field_simp [hmuV.ne']
      ring
    rw [intervalIntegral.integral_congr_ae hderiv_ae] at hftc
    have hmul : Xv s = Real.exp (-m.muV g * s) * Q s := by
      dsimp only [Q]
      rw [← mul_assoc, ← Real.exp_add, show -m.muV g * s + m.muV g * s = 0 by ring,
        Real.exp_zero, one_mul]
    change Xv s = _
    rw [hmul, ← hftc, ← intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun r => Real.exp (-m.muV g * s) *
        (Real.exp (m.muV g * r) * ((P.path r g).iv + (P.path r g).rv))) s
      (a := (0 : ℝ)) (b := s)
    simp only [sub_zero, sub_self] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hs] at hv
    have hsv : 0 ≤ s - v := sub_nonneg.mpr hv.2
    have htv : s - v ≤ t - v := by linarith
    rw [cOp_solZ_eq hm hP g hsv htv, cOp_solZ_eq hm hP g le_rfl (hsv.trans htv)]
    have hiv0 : (P.path 0 g).iv = 0 := by simpa using ((hP.solves g).2.2.2.2.2.1 0 le_rfl).2
    have hrv0 : (P.path 0 g).rv = 0 := by simpa using ((hP.solves g).2.2.2.2.2.2 0 le_rfl).2
    rw [hiv0, hrv0, ← mul_assoc, ← Real.exp_add]
    have hexp_eq : -m.muV g * s + m.muV g * (s - v) = -m.muV g * v := by ring
    rw [hexp_eq]
    ring
  -- Combine `hX_eq` and `hXv_eq` into `psiOp`
  have hcA_cont : ContinuousOn (fun v => cOp m P.rate (solZ m P) g 0 (t - v)) (Icc 0 t) := by
    have h1 : ContinuousOn (fun r => (P.path r g).i + (P.path r g).r - m.initialI g) (Icc 0 t) :=
      ((balance_continuousOn ht (hP.solves g).2.2.1).add
        (balance_continuousOn ht (hP.solves g).2.2.2.1)).sub continuousOn_const
    have h2 : ContinuousOn
        (fun v => (P.path (t - v) g).i + (P.path (t - v) g).r - m.initialI g) (Icc 0 t) :=
      h1.comp (continuous_sub_id t).continuousOn
        (fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩)
    refine h2.congr fun v hv => ?_
    rw [cOp_solZ_eq hm hP g le_rfl (by linarith [hv.2])]
    have hiv0 : (P.path 0 g).iv = 0 := by simpa using ((hP.solves g).2.2.2.2.2.1 0 le_rfl).2
    have hrv0 : (P.path 0 g).rv = 0 := by simpa using ((hP.solves g).2.2.2.2.2.2 0 le_rfl).2
    rw [hiv0, hrv0]; ring
  have hcB_cont : ContinuousOn
      (fun v => cOp m P.rate (solZ m P) g (s - v) (t - v)) (Icc 0 s) := by
    have h1 : ContinuousOn
        (fun v => ((P.path (t - v) g).i + (P.path (t - v) g).r - m.initialI g) +
          ((P.path (s - v) g).iv + (P.path (s - v) g).rv)) (Icc 0 s) := by
      have hu : ContinuousOn (fun r => (P.path r g).i + (P.path r g).r - m.initialI g) (Icc 0 t) :=
        ((balance_continuousOn ht (hP.solves g).2.2.1).add
          (balance_continuousOn ht (hP.solves g).2.2.2.1)).sub continuousOn_const
      have hv : ContinuousOn (fun r => (P.path r g).iv + (P.path r g).rv) (Icc 0 s) :=
        (balance_continuousOn hs (hP.solves g).2.2.2.2.2.1).add
          (balance_continuousOn hs (hP.solves g).2.2.2.2.2.2)
      exact (hu.comp (continuous_sub_id t).continuousOn
        (fun v h => ⟨by linarith [h.2], by linarith [h.1]⟩)).add
        (hv.comp (continuous_sub_id s).continuousOn
          (fun v h => ⟨by linarith [h.2], by linarith [h.1]⟩))
    exact h1.congr fun v hv => cOp_solZ_eq hm hP g (by linarith [hv.2]) (by linarith)
  have hint_I0 : IntervalIntegrable (fun v => Real.exp (-m.muU g * v) * m.initialI g) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable _ _
  have hint_A0t : IntervalIntegrable
      (fun v => Real.exp (-m.muU g * v) * cOp m P.rate (solZ m P) g 0 (t - v)) volume 0 t :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hcA_cont).mono (by rw [uIcc_of_le ht])).intervalIntegrable
  have hint_A0s : IntervalIntegrable
      (fun v => Real.exp (-m.muU g * v) * cOp m P.rate (solZ m P) g 0 (t - v)) volume 0 s :=
    hint_A0t.mono_set (by rw [uIcc_of_le hs, uIcc_of_le ht]; exact Icc_subset_Icc le_rfl hst)
  have hint_Ast : IntervalIntegrable
      (fun v => Real.exp (-m.muU g * v) * cOp m P.rate (solZ m P) g 0 (t - v)) volume s t :=
    hint_A0t.mono_set (by rw [uIcc_of_le hst, uIcc_of_le ht]; exact Icc_subset_Icc hs le_rfl)
  have hint_AV0s : IntervalIntegrable
      (fun v => Real.exp (-m.muV g * v) * cOp m P.rate (solZ m P) g 0 (t - v)) volume 0 s :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hcA_cont.mono (Icc_subset_Icc le_rfl hst))).mono (by rw [uIcc_of_le hs])).intervalIntegrable
  have hint_BV0s : IntervalIntegrable
      (fun v => Real.exp (-m.muV g * v) * cOp m P.rate (solZ m P) g (s - v) (t - v)) volume 0 s :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hcB_cont).mono (by rw [uIcc_of_le hs])).intervalIntegrable
  change (P.path t g).r / m.muU g + (P.path s g).rv / m.muV g = psiOp m P.rate (solZ m P) g s t
  unfold psiOp
  rw [hX_eq, hXv_eq]
  have h1 : (∫ v in (0 : ℝ)..t,
      Real.exp (-m.muU g * v) * (m.initialI g + cOp m P.rate (solZ m P) g 0 (t - v))) =
      (∫ v in (0 : ℝ)..t, Real.exp (-m.muU g * v) * m.initialI g) +
      (∫ v in (0 : ℝ)..s, Real.exp (-m.muU g * v) * cOp m P.rate (solZ m P) g 0 (t - v)) +
      (∫ v in s..t, Real.exp (-m.muU g * v) * cOp m P.rate (solZ m P) g 0 (t - v)) := by
    have hsplit : (fun v => Real.exp (-m.muU g * v) *
        (m.initialI g + cOp m P.rate (solZ m P) g 0 (t - v))) =
        fun v => Real.exp (-m.muU g * v) * m.initialI g +
          Real.exp (-m.muU g * v) * cOp m P.rate (solZ m P) g 0 (t - v) := by
      funext v; ring
    rw [hsplit, intervalIntegral.integral_add hint_I0 hint_A0t,
      ← intervalIntegral.integral_add_adjacent_intervals hint_A0s hint_Ast]
    ring
  have h2 : (∫ v in (0 : ℝ)..s,
      Real.exp (-m.muV g * v) *
        (cOp m P.rate (solZ m P) g (s - v) (t - v) - cOp m P.rate (solZ m P) g 0 (t - v))) =
      (∫ v in (0 : ℝ)..s, Real.exp (-m.muV g * v) * cOp m P.rate (solZ m P) g (s - v) (t - v)) -
      (∫ v in (0 : ℝ)..s, Real.exp (-m.muV g * v) * cOp m P.rate (solZ m P) g 0 (t - v)) := by
    have hsplit : (fun v => Real.exp (-m.muV g * v) *
        (cOp m P.rate (solZ m P) g (s - v) (t - v) - cOp m P.rate (solZ m P) g 0 (t - v))) =
        fun v => Real.exp (-m.muV g * v) * cOp m P.rate (solZ m P) g (s - v) (t - v) -
          Real.exp (-m.muV g * v) * cOp m P.rate (solZ m P) g 0 (t - v) := by
      funext v; ring
    rw [hsplit, intervalIntegral.integral_sub hint_BV0s hint_AV0s]
  have h3 : (∫ v in (0 : ℝ)..s,
      (Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v)) *
        cOp m P.rate (solZ m P) g 0 (t - v)) =
      (∫ v in (0 : ℝ)..s, Real.exp (-m.muU g * v) * cOp m P.rate (solZ m P) g 0 (t - v)) -
      (∫ v in (0 : ℝ)..s, Real.exp (-m.muV g * v) * cOp m P.rate (solZ m P) g 0 (t - v)) := by
    have hsplit : (fun v => (Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v)) *
        cOp m P.rate (solZ m P) g 0 (t - v)) =
        fun v => Real.exp (-m.muU g * v) * cOp m P.rate (solZ m P) g 0 (t - v) -
          Real.exp (-m.muV g * v) * cOp m P.rate (solZ m P) g 0 (t - v) := by
      funext v; ring
    rw [hsplit, intervalIntegral.integral_sub hint_A0s hint_AV0s]
  linarith [h1, h2, h3]

/-- Integration-by-parts domination: if `Q` dominates `P`, then
`cOp Q (solZ P) ≤ cOp P (solZ P)`. -/
private lemma cOp_dom_le {m : Model ι} (hm : m.Valid) {P Q : Program ι}
    (hP : Admissible m P) (hQ : Admissible m Q) (hdom : Dominates Q P)
    (g : ι) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) :
    cOp m Q.rate (solZ m P) g r₁ r₂ ≤ cOp m P.rate (solZ m P) g r₁ r₂ := by
  have hr₂ : 0 ≤ r₂ := hr₁.trans hr₁₂
  have hsz_nn := model_size_nonneg hm g
  have hratio_nn : 0 ≤ m.initialS g / m.size g := div_nonneg (hm.initial g).1 hsz_nn
  obtain ⟨M, hM, hfoi⟩ := foi_bound hm hP.solves
  -- Helper: IBP formula for any admissible program `V` at fixed `P`'s hazards
  have hibp : ∀ (V : Program ι), Admissible m V →
      (m.size g - doses (V.rate g) r₂) * Real.exp (-lamUOfZ m (solZ m P) g r₂) +
        (∫ τ in r₁..r₂, V.rate g τ * Real.exp (-lamUOfZ m (solZ m P) g τ)) +
        (∫ τ in (0 : ℝ)..r₁, V.rate g τ * Real.exp (-expArgOfZ m (solZ m P) g τ r₁)) =
      m.size g * Real.exp (-cumFoiU m P.path g r₂) +
        (∫ τ in r₁..r₂,
          doses (V.rate g) τ * (foiU m P.path g τ * Real.exp (-cumFoiU m P.path g τ))) +
        (∫ τ in (0 : ℝ)..r₁,
          doses (V.rate g) τ *
            ((foiU m P.path g τ - foiV m P.path g τ) *
              Real.exp (-(cumFoiU m P.path g τ + cumFoiV m P.path g r₁ -
                cumFoiV m P.path g τ)))) := by
    intro V hV
    obtain ⟨K, hK⟩ := hV.bounded g
    have hK_nn : 0 ≤ K := le_trans (abs_nonneg _) (hK 0)
    have hW_bal := doses_balance fun r _ => (hV.integrable g).intervalIntegrable
    have hW_ac01 : AbsolutelyContinuousOnInterval (doses (V.rate g)) 0 r₁ :=
      balance_ac hr₁ hK_nn hW_bal (fun τ _ => hK τ)
    have hW_ac12 : AbsolutelyContinuousOnInterval (doses (V.rate g)) r₁ r₂ := by
      have hlip : LipschitzOnWith K.toNNReal (doses (V.rate g)) (uIcc r₁ r₂) := by
        rw [uIcc_of_le hr₁₂]
        exact (balance_lipschitzOn hr₂ hK_nn hW_bal (fun τ _ => hK τ)).mono
          (Icc_subset_Icc hr₁ le_rfl)
      exact hlip.absolutelyContinuousOnInterval
    -- `f₂(τ) = exp(-cumFoiU(τ))` is AC on `[r₁, r₂]`
    let f₂ : ℝ → ℝ := fun τ => Real.exp (-cumFoiU m P.path g τ)
    have hf₂_ac : AbsolutelyContinuousOnInterval f₂ r₁ r₂ := by
      have hΛ_lip : LipschitzOnWith M.toNNReal (fun τ => -cumFoiU m P.path g τ) (Icc r₁ r₂) := by
        have h := (balance_lipschitzOn hr₂ hM (cumFoiU_balance hm hP.solves g)
          (fun τ hτ => (hfoi g τ hτ.1).1)).mono (Icc_subset_Icc hr₁ le_rfl)
        rw [lipschitzOnWith_iff_dist_le_mul] at h ⊢
        intro a ha b hb
        simpa [Real.dist_eq, abs_neg, neg_sub_neg] using h a ha b hb
      exact exp_ac_of_lipschitzOn (B := 0) hr₁₂ hM hΛ_lip fun τ hτ => by
        rw [neg_nonpos, (cumFoiU_balance hm hP.solves g τ (hr₁.trans hτ.1)).2, zero_add]
        exact intervalIntegral.integral_nonneg (hr₁.trans hτ.1) fun s hs =>
          (foiV_le_foiU hm hP.solves g hs.1).1.trans (foiV_le_foiU hm hP.solves g hs.1).2
    -- `f₁(τ) = exp(-(cumFoiU(τ) + cumFoiV(r₁) - cumFoiV(τ)))` is AC on `[0, r₁]`
    let f₁ : ℝ → ℝ := fun τ =>
      Real.exp (-(cumFoiU m P.path g τ + cumFoiV m P.path g r₁ - cumFoiV m P.path g τ))
    have hf₁_ac : AbsolutelyContinuousOnInterval f₁ 0 r₁ := by
      have hΛU_lip := balance_lipschitzOn hr₁ hM (cumFoiU_balance hm hP.solves g)
        (fun τ hτ => (hfoi g τ hτ.1).1)
      have hΛV_lip := balance_lipschitzOn hr₁ hM (cumFoiV_balance hm hP.solves g)
        (fun τ hτ => (hfoi g τ hτ.1).2)
      have harg_lip : LipschitzOnWith (2 * M).toNNReal
          (fun τ => -(cumFoiU m P.path g τ + cumFoiV m P.path g r₁ - cumFoiV m P.path g τ))
          (Icc 0 r₁) := by
        rw [lipschitzOnWith_iff_dist_le_mul] at hΛU_lip hΛV_lip ⊢
        intro a ha b hb
        rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
        have h1 := hΛU_lip a ha b hb
        have h2 := hΛV_lip a ha b hb
        rw [Real.dist_eq, Real.coe_toNNReal M hM] at h1 h2
        have hdiff : -(cumFoiU m P.path g a + cumFoiV m P.path g r₁ - cumFoiV m P.path g a) -
            -(cumFoiU m P.path g b + cumFoiV m P.path g r₁ - cumFoiV m P.path g b) =
            (cumFoiU m P.path g b - cumFoiU m P.path g a) +
              (cumFoiV m P.path g a - cumFoiV m P.path g b) := by ring
        rw [hdiff]
        have := abs_add_le (cumFoiU m P.path g b - cumFoiU m P.path g a)
          (cumFoiV m P.path g a - cumFoiV m P.path g b)
        rw [abs_sub_comm (cumFoiU m P.path g b)] at this
        linarith
      exact exp_ac_of_lipschitzOn (B := 0) hr₁ (by positivity) harg_lip fun τ hτ => by
        rw [neg_nonpos]
        have h1 : 0 ≤ cumFoiU m P.path g τ - cumFoiV m P.path g τ := by
          rw [(cumFoiU_balance hm hP.solves g τ hτ.1).2,
            (cumFoiV_balance hm hP.solves g τ hτ.1).2, zero_add, zero_add,
            ← intervalIntegral.integral_sub
              ((cumFoiU_balance hm hP.solves g τ hτ.1).1)
              ((cumFoiV_balance hm hP.solves g τ hτ.1).1)]
          exact intervalIntegral.integral_nonneg hτ.1 fun s hs =>
            sub_nonneg.mpr (foiV_le_foiU hm hP.solves g hs.1).2
        have h2 : 0 ≤ cumFoiV m P.path g r₁ := by
          rw [(cumFoiV_balance hm hP.solves g r₁ hr₁).2, zero_add]
          exact intervalIntegral.integral_nonneg hr₁ fun s hs =>
            (foiV_le_foiU hm hP.solves g hs.1).1
        linarith
    -- IBP on `[r₁, r₂]`
    have hibp2 := hf₂_ac.integral_mul_deriv_eq_deriv_mul hW_ac12
    have h2_lhs : ∫ τ in r₁..r₂, f₂ τ * deriv (doses (V.rate g)) τ =
        ∫ τ in r₁..r₂, V.rate g τ * Real.exp (-lamUOfZ m (solZ m P) g τ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have h1 := (ae_restrict_iff' measurableSet_Ioo).mp (balance_ae_hasDerivAt hr₂ hW_bal)
      have hne1 : ∀ᵐ τ : ℝ, τ ≠ r₁ := measure_eq_zero_iff_ae_notMem.mp (measure_singleton r₁)
      have hne2 : ∀ᵐ τ : ℝ, τ ≠ r₂ := measure_eq_zero_iff_ae_notMem.mp (measure_singleton r₂)
      filter_upwards [h1, hne1, hne2] with τ hτ h1ne h2ne hmem
      rw [uIoc_of_le hr₁₂] at hmem
      have hioo : τ ∈ Ioo 0 r₂ := ⟨lt_of_le_of_lt hr₁ hmem.1, lt_of_le_of_ne hmem.2 h2ne⟩
      rw [(hτ hioo).deriv, lamUOfZ_solZ hP g τ]
      dsimp only [f₂]
      ring
    have h2_rhs : ∫ τ in r₁..r₂, deriv f₂ τ * doses (V.rate g) τ =
        -(∫ τ in r₁..r₂,
          doses (V.rate g) τ * (foiU m P.path g τ * Real.exp (-cumFoiU m P.path g τ))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      have h1 := (ae_restrict_iff' measurableSet_Ioo).mp
        (balance_ae_hasDerivAt hr₂ (cumFoiU_balance hm hP.solves g))
      have hne2 : ∀ᵐ τ : ℝ, τ ≠ r₂ := measure_eq_zero_iff_ae_notMem.mp (measure_singleton r₂)
      filter_upwards [h1, hne2] with τ hτ h2ne hmem
      rw [uIoc_of_le hr₁₂] at hmem
      have hioo : τ ∈ Ioo 0 r₂ := ⟨lt_of_le_of_lt hr₁ hmem.1, lt_of_le_of_ne hmem.2 h2ne⟩
      have hd : HasDerivAt f₂ (Real.exp (-cumFoiU m P.path g τ) * (-foiU m P.path g τ)) τ :=
        (hτ hioo).neg.exp
      rw [hd.deriv]
      ring
    -- IBP on `[0, r₁]`
    have hibp1 := hf₁_ac.integral_mul_deriv_eq_deriv_mul hW_ac01
    have h1_lhs : ∫ τ in (0 : ℝ)..r₁, f₁ τ * deriv (doses (V.rate g)) τ =
        ∫ τ in (0 : ℝ)..r₁, V.rate g τ * Real.exp (-expArgOfZ m (solZ m P) g τ r₁) := by
      refine intervalIntegral.integral_congr_ae ?_
      have h1 := (ae_restrict_iff' measurableSet_Ioo).mp (balance_ae_hasDerivAt hr₁ hW_bal)
      have hne1 : ∀ᵐ τ : ℝ, τ ≠ r₁ := measure_eq_zero_iff_ae_notMem.mp (measure_singleton r₁)
      filter_upwards [h1, hne1] with τ hτ h1ne hmem
      rw [uIoc_of_le hr₁] at hmem
      have hioo : τ ∈ Ioo 0 r₁ := ⟨hmem.1, lt_of_le_of_ne hmem.2 h1ne⟩
      rw [(hτ hioo).deriv, expArgOfZ_solZ hP g τ r₁]
      dsimp only [f₁]
      ring
    have h1_rhs : ∫ τ in (0 : ℝ)..r₁, deriv f₁ τ * doses (V.rate g) τ =
        -(∫ τ in (0 : ℝ)..r₁,
          doses (V.rate g) τ *
            ((foiU m P.path g τ - foiV m P.path g τ) *
              Real.exp (-(cumFoiU m P.path g τ + cumFoiV m P.path g r₁ -
                cumFoiV m P.path g τ)))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      have h1 := (ae_restrict_iff' measurableSet_Ioo).mp
        (balance_ae_hasDerivAt hr₁ (cumFoiU_balance hm hP.solves g))
      have h2 := (ae_restrict_iff' measurableSet_Ioo).mp
        (balance_ae_hasDerivAt hr₁ (cumFoiV_balance hm hP.solves g))
      have hne1 : ∀ᵐ τ : ℝ, τ ≠ r₁ := measure_eq_zero_iff_ae_notMem.mp (measure_singleton r₁)
      filter_upwards [h1, h2, hne1] with τ hτ1 hτ2 h1ne hmem
      rw [uIoc_of_le hr₁] at hmem
      have hioo : τ ∈ Ioo 0 r₁ := ⟨hmem.1, lt_of_le_of_ne hmem.2 h1ne⟩
      have hd_arg : HasDerivAt
          (fun s => -(cumFoiU m P.path g s + cumFoiV m P.path g r₁ - cumFoiV m P.path g s))
          (-(foiU m P.path g τ - foiV m P.path g τ)) τ := by
        have h := (((hτ1 hioo).add_const (cumFoiV m P.path g r₁)).fun_sub (hτ2 hioo)).neg
        convert h using 1
      have hd : HasDerivAt f₁
          (Real.exp (-(cumFoiU m P.path g τ + cumFoiV m P.path g r₁ - cumFoiV m P.path g τ)) *
            (-(foiU m P.path g τ - foiV m P.path g τ))) τ :=
        hd_arg.exp
      rw [hd.deriv]
      ring
    have hW0 : doses (V.rate g) 0 = 0 := by simp [doses]
    have hf1_r1 : f₁ r₁ = f₂ r₁ := by simp [f₁, f₂]
    rw [h2_lhs, h2_rhs] at hibp2
    rw [h1_lhs, h1_rhs, hW0, mul_zero, sub_zero, hf1_r1] at hibp1
    rw [lamUOfZ_solZ hP g r₂]
    dsimp only [f₂] at hibp2 hibp1
    linarith
  unfold cOp
  have hQ_ibp := hibp Q hQ
  have hP_ibp := hibp P hP
  suffices hge :
      (m.size g - doses (P.rate g) r₂) * Real.exp (-lamUOfZ m (solZ m P) g r₂) +
        (∫ τ in r₁..r₂, P.rate g τ * Real.exp (-lamUOfZ m (solZ m P) g τ)) +
        (∫ τ in (0 : ℝ)..r₁, P.rate g τ * Real.exp (-expArgOfZ m (solZ m P) g τ r₁)) ≤
      (m.size g - doses (Q.rate g) r₂) * Real.exp (-lamUOfZ m (solZ m P) g r₂) +
        (∫ τ in r₁..r₂, Q.rate g τ * Real.exp (-lamUOfZ m (solZ m P) g τ)) +
        (∫ τ in (0 : ℝ)..r₁, Q.rate g τ * Real.exp (-expArgOfZ m (solZ m P) g τ r₁)) by
    nlinarith [mul_le_mul_of_nonneg_left hge hratio_nn]
  rw [hP_ibp, hQ_ibp]
  have hint_fn : ∀ (V : Program ι), Admissible m V →
      IntervalIntegrable
        (fun τ => doses (V.rate g) τ * (foiU m P.path g τ * Real.exp (-cumFoiU m P.path g τ)))
        volume r₁ r₂ ∧
      IntervalIntegrable
        (fun τ => doses (V.rate g) τ *
          ((foiU m P.path g τ - foiV m P.path g τ) *
            Real.exp (-(cumFoiU m P.path g τ + cumFoiV m P.path g r₁ - cumFoiV m P.path g τ))))
        volume 0 r₁ := by
    intro V hV
    have hW_cont : ContinuousOn (doses (V.rate g)) (Icc 0 r₂) :=
      doses_continuousOn (fun r _ => (hV.integrable g).intervalIntegrable) hr₂
    have h1 : IntervalIntegrable (foiU m P.path g) volume r₁ r₂ :=
      ((cumFoiU_balance hm hP.solves g r₂ hr₂).1).mono_set
        (by rw [uIcc_of_le hr₁₂, uIcc_of_le hr₂]; exact Icc_subset_Icc hr₁ le_rfl)
    have h2 : IntervalIntegrable (fun τ => foiU m P.path g τ - foiV m P.path g τ) volume 0 r₁ :=
      ((cumFoiU_balance hm hP.solves g r₁ hr₁).1).sub ((cumFoiV_balance hm hP.solves g r₁ hr₁).1)
    have hc1 : ContinuousOn (fun τ => doses (V.rate g) τ * Real.exp (-cumFoiU m P.path g τ))
        (uIcc r₁ r₂) := by
      rw [uIcc_of_le hr₁₂]
      exact (hW_cont.mono (Icc_subset_Icc hr₁ le_rfl)).mul
        ((Real.continuous_exp.comp continuous_neg).comp_continuousOn
          ((balance_continuousOn hr₂ (cumFoiU_balance hm hP.solves g)).mono
            (Icc_subset_Icc hr₁ le_rfl)))
    have hc2 : ContinuousOn
        (fun τ => doses (V.rate g) τ *
          Real.exp (-(cumFoiU m P.path g τ + cumFoiV m P.path g r₁ - cumFoiV m P.path g τ)))
        (uIcc 0 r₁) := by
      rw [uIcc_of_le hr₁]
      exact (hW_cont.mono (Icc_subset_Icc le_rfl hr₁₂)).mul
        ((Real.continuous_exp.comp continuous_neg).comp_continuousOn
          (((balance_continuousOn hr₁ (cumFoiU_balance hm hP.solves g)).add continuousOn_const).sub
            (balance_continuousOn hr₁ (cumFoiV_balance hm hP.solves g))))
    constructor
    · have h := h1.mul_continuousOn hc1
      refine h.congr (fun τ _ => by ring)
    · have h := h2.mul_continuousOn hc2
      refine h.congr (fun τ _ => by ring)
  have hle1 : ∫ τ in r₁..r₂,
      doses (P.rate g) τ * (foiU m P.path g τ * Real.exp (-cumFoiU m P.path g τ)) ≤
      ∫ τ in r₁..r₂,
      doses (Q.rate g) τ * (foiU m P.path g τ * Real.exp (-cumFoiU m P.path g τ)) :=
    intervalIntegral.integral_mono_on hr₁₂ (hint_fn P hP).1 (hint_fn Q hQ).1 fun τ hτ =>
      mul_le_mul_of_nonneg_right (hdom g τ (hr₁.trans hτ.1))
        (mul_nonneg ((foiV_le_foiU hm hP.solves g (hr₁.trans hτ.1)).1.trans
          (foiV_le_foiU hm hP.solves g (hr₁.trans hτ.1)).2) (Real.exp_pos _).le)
  have hle2 : ∫ τ in (0 : ℝ)..r₁,
      doses (P.rate g) τ * ((foiU m P.path g τ - foiV m P.path g τ) *
        Real.exp (-(cumFoiU m P.path g τ + cumFoiV m P.path g r₁ - cumFoiV m P.path g τ))) ≤
      ∫ τ in (0 : ℝ)..r₁,
      doses (Q.rate g) τ * ((foiU m P.path g τ - foiV m P.path g τ) *
        Real.exp (-(cumFoiU m P.path g τ + cumFoiV m P.path g r₁ - cumFoiV m P.path g τ))) :=
    intervalIntegral.integral_mono_on hr₁ (hint_fn P hP).2 (hint_fn Q hQ).2 fun τ hτ =>
      mul_le_mul_of_nonneg_right (hdom g τ hτ.1)
        (mul_nonneg (sub_nonneg.mpr (foiV_le_foiU hm hP.solves g hτ.1).2) (Real.exp_pos _).le)
  linarith

/-- Continuity of `Z` on the triangle `{(s, t) | 0 ≤ s ∧ s ≤ t ∧ t ≤ T}`. -/
private def IsContTri (T : ℝ) (Z : ι → ℝ → ℝ → ℝ) : Prop :=
  ∀ g : ι, ContinuousOn (fun p : ℝ × ℝ => Z g p.1 p.2) {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}

private lemma solZ_isContTri {m : Model ι} {P : Program ι} (hP : Admissible m P)
    {T : ℝ} (hT : 0 ≤ T) : IsContTri T (solZ m P) := by
  intro g
  let Tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}
  have hR := (balance_continuousOn hT (hP.solves g).2.2.2.1).div_const (m.muU g)
  have hRv := (balance_continuousOn hT (hP.solves g).2.2.2.2.2.2).div_const (m.muV g)
  refine (hR.comp (s := Tri) continuous_snd.continuousOn
    (fun p hp => ⟨hp.1.trans hp.2.1, hp.2.2⟩)).add
    (hRv.comp (s := Tri) continuous_fst.continuousOn
      (fun p hp => ⟨hp.1, hp.2.1.trans hp.2.2⟩))

private lemma continuousOn_int3_kernel {u : ℝ → ℝ} (hint : Integrable u)
    (hb : ∃ K, ∀ t, |u t| ≤ K) {T : ℝ} (hT : 0 ≤ T) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}) :
    ContinuousOn (fun r₁ : ℝ => ∫ τ in (0 : ℝ)..r₁, u τ * Real.exp (-F (τ, r₁))) (Icc 0 T) := by
  obtain ⟨K, hK⟩ := hb
  have hK_nn : 0 ≤ K := le_trans (abs_nonneg _) (hK 0)
  have hTri_comp : IsCompact {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T} := by
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_
      (fun p hp => ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩)
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have hE_exp_cont : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-F p))
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T} :=
    (Real.continuous_exp.comp continuous_neg).comp_continuousOn hF
  obtain ⟨M_e, hMe⟩ := hTri_comp.exists_bound_of_continuousOn hE_exp_cont
  have hMe_nn : 0 ≤ M_e := le_trans (norm_nonneg _) (hMe (0, 0) ⟨le_rfl, le_rfl, hT⟩)
  have hunif := hTri_comp.uniformContinuousOn_of_continuous hE_exp_cont
  rw [Metric.continuousOn_iff]
  intro r₁ hr₁ ε hε
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp hunif
    (ε / (2 * (K + 1) * (T + 1))) (by positivity)
  let δ : ℝ := min δ₁ (ε / (2 * (K + 1) * (M_e + 1)))
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  refine ⟨δ, hδ, fun r₂ hr₂ hdist => ?_⟩
  have hint_f : ∀ r ∈ Icc 0 T, ∀ a b : ℝ, a ∈ Icc 0 r → b ∈ Icc 0 r →
      IntervalIntegrable (fun τ => u τ * Real.exp (-F (τ, r))) volume a b := by
    intro r hr a b ha hb
    have hc_r : ContinuousOn (fun τ => Real.exp (-F (τ, r))) (Icc 0 r) :=
      hE_exp_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun τ hτ => ⟨hτ.1, hτ.2, hr.2⟩
    have hc_u : ContinuousOn (fun τ => Real.exp (-F (τ, r))) (uIcc a b) :=
      hc_r.mono (Set.uIcc_subset_Icc ha hb)
    exact hint.intervalIntegrable.mul_continuousOn hc_u
  wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
  · rw [dist_comm] at hdist ⊢
    exact this r₂ hr₂ r₁ hr₁ hdist (le_of_not_ge hle)
  have hsplit : (∫ τ in (0 : ℝ)..r₂, u τ * Real.exp (-F (τ, r₂))) -
      (∫ τ in (0 : ℝ)..r₁, u τ * Real.exp (-F (τ, r₁))) =
      (∫ τ in (0 : ℝ)..r₁, u τ * (Real.exp (-F (τ, r₂)) - Real.exp (-F (τ, r₁)))) +
      (∫ τ in r₁..r₂, u τ * Real.exp (-F (τ, r₂))) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_f r₂ hr₂ 0 r₁ ⟨le_rfl, hr₂.1⟩ ⟨hr₁.1, hle⟩)
      (hint_f r₂ hr₂ r₁ r₂ ⟨hr₁.1, hle⟩ ⟨hr₂.1, le_rfl⟩)
    have hsub := intervalIntegral.integral_sub
      (hint_f r₂ hr₂ 0 r₁ ⟨le_rfl, hr₂.1⟩ ⟨hr₁.1, hle⟩)
      (hint_f r₁ hr₁ 0 r₁ ⟨le_rfl, hr₁.1⟩ ⟨hr₁.1, le_rfl⟩)
    have hfac : (fun τ => u τ * Real.exp (-F (τ, r₂)) - u τ * Real.exp (-F (τ, r₁))) =
        fun τ => u τ * (Real.exp (-F (τ, r₂)) - Real.exp (-F (τ, r₁))) := by
      funext τ; ring
    rw [hfac] at hsub
    linarith
  rw [Real.dist_eq, hsplit]
  have ht1 : |∫ τ in (0 : ℝ)..r₁,
      u τ * (Real.exp (-F (τ, r₂)) - Real.exp (-F (τ, r₁)))| ≤ ε / 2 := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := K * (ε / (2 * (K + 1) * (T + 1))))
      (f := fun τ => u τ * (Real.exp (-F (τ, r₂)) - Real.exp (-F (τ, r₁))))
      (a := 0) (b := r₁) fun τ hτ => by
        rw [uIoc_of_le hr₁.1] at hτ
        have hpd : dist (τ, r₂) (τ, r₁) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact lt_of_lt_of_le hdist (min_le_left _ _)
        have huc' := huc (τ, r₂) ⟨hτ.1.le, hτ.2.trans hle, hr₂.2⟩
          (τ, r₁) ⟨hτ.1.le, hτ.2, hr₁.2⟩ hpd
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hK τ) (le_of_lt (by simpa [Real.dist_eq] using huc'))
          (abs_nonneg _) hK_nn
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hr₁.1] at hbd
    have h1 : K * (ε / (2 * (K + 1) * (T + 1))) * r₁ ≤
        (K + 1) * (ε / (2 * (K + 1) * (T + 1))) * (T + 1) := by
      have hq : 0 ≤ ε / (2 * (K + 1) * (T + 1)) := by positivity
      have ha : K * (ε / (2 * (K + 1) * (T + 1))) ≤
          (K + 1) * (ε / (2 * (K + 1) * (T + 1))) := by nlinarith
      exact mul_le_mul ha (by linarith [hr₁.2]) hr₁.1 (by positivity)
    have h2 : (K + 1) * (ε / (2 * (K + 1) * (T + 1))) * (T + 1) = ε / 2 := by
      field_simp
    linarith
  have ht2 : |∫ τ in r₁..r₂, u τ * Real.exp (-F (τ, r₂))| < ε / 2 := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := K * M_e)
      (f := fun τ => u τ * Real.exp (-F (τ, r₂)))
      (a := r₁) (b := r₂) fun τ hτ => by
        rw [uIoc_of_le hle] at hτ
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hK τ)
          (by simpa [Real.norm_eq_abs] using hMe (τ, r₂) ⟨hr₁.1.trans hτ.1.le, hτ.2, hr₂.2⟩)
          (abs_nonneg _) hK_nn
    rw [Real.norm_eq_abs, ← Real.dist_eq] at hbd
    have hd2 : dist r₂ r₁ < ε / (2 * (K + 1) * (M_e + 1)) :=
      lt_of_lt_of_le hdist (min_le_right _ _)
    calc
      |∫ τ in r₁..r₂, u τ * Real.exp (-F (τ, r₂))|
          ≤ K * M_e * dist r₂ r₁ := hbd
      _ ≤ (K + 1) * (M_e + 1) * dist r₂ r₁ := by
          have : K * M_e ≤ (K + 1) * (M_e + 1) := by nlinarith
          exact mul_le_mul_of_nonneg_right this dist_nonneg
      _ < (K + 1) * (M_e + 1) * (ε / (2 * (K + 1) * (M_e + 1))) :=
          mul_lt_mul_of_pos_left hd2 (by positivity)
      _ = ε / 2 := by field_simp
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma cOp_int3_continuousOn {m : Model ι} {Q : Program ι} (hQ : Admissible m Q)
    {T : ℝ} (hT : 0 ≤ T) {Z : ι → ℝ → ℝ → ℝ} (g : ι)
    (hexpArg_cont : ContinuousOn (fun p : ℝ × ℝ => expArgOfZ m Z g p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}) :
    ContinuousOn
      (fun r₁ : ℝ => ∫ τ in (0 : ℝ)..r₁, Q.rate g τ * Real.exp (-expArgOfZ m Z g τ r₁))
      (Icc 0 T) :=
  continuousOn_int3_kernel (hQ.integrable g) (hQ.bounded g) hT hexpArg_cont

private lemma continuousOn_parametric_intervalIntegral {Tri : Set (ℝ × ℝ)}
    (hTri_comp : IsCompact Tri) {p_base : ℝ × ℝ} (hp_base : p_base ∈ Tri)
    {a b : ℝ × ℝ → ℝ} {F : ℝ → ℝ × ℝ → ℝ}
    (ha : ContinuousOn a Tri) (hb : ContinuousOn b Tri)
    (hab : ∀ p ∈ Tri, a p ≤ b p)
    (hF : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => F q.1 q.2)
      {q : ℝ × (ℝ × ℝ) | q.2 ∈ Tri ∧ a q.2 ≤ q.1 ∧ q.1 ≤ b q.2}) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ v in a p..b p, F v p) Tri := by
  let S : Set (ℝ × (ℝ × ℝ)) := {q : ℝ × (ℝ × ℝ) | q.2 ∈ Tri ∧ a q.2 ≤ q.1 ∧ q.1 ≤ b q.2}
  obtain ⟨Ma, hMa⟩ := hTri_comp.exists_bound_of_continuousOn ha
  obtain ⟨Mb, hMb⟩ := hTri_comp.exists_bound_of_continuousOn hb
  have hS_comp : IsCompact S := by
    refine (isCompact_Icc (a := -max Ma Mb) (b := max Ma Mb)).prod hTri_comp |>.of_isClosed_subset
      ?_ ?_
    · have hc1 : IsClosed {q : ℝ × (ℝ × ℝ) | q.2 ∈ Tri} :=
        hTri_comp.isClosed.preimage continuous_snd
      have hc2 : IsClosed {q : ℝ × (ℝ × ℝ) | q.2 ∈ Tri ∧ a q.2 ≤ q.1} :=
        hc1.isClosed_le (ha.comp continuous_snd.continuousOn (fun _ hq => hq)) continuousOn_fst
      have hc3 : IsClosed {q : ℝ × (ℝ × ℝ) | q.2 ∈ Tri ∧ q.1 ≤ b q.2} :=
        hc1.isClosed_le continuousOn_fst (hb.comp continuous_snd.continuousOn (fun _ hq => hq))
      have heqS : S = {q | q.2 ∈ Tri ∧ a q.2 ≤ q.1} ∩ {q | q.2 ∈ Tri ∧ q.1 ≤ b q.2} := by
        ext q; simp [S]; tauto
      rw [heqS]
      exact hc2.inter hc3
    · intro ⟨v, p⟩ ⟨hp, hv1, hv2⟩
      have h1 : |a p| ≤ Ma := by simpa [Real.norm_eq_abs] using hMa p hp
      have h2 : |b p| ≤ Mb := by simpa [Real.norm_eq_abs] using hMb p hp
      refine ⟨⟨?_, ?_⟩, hp⟩
      · have := (abs_le.mp h1).1; linarith [le_max_left Ma Mb]
      · have := (abs_le.mp h2).2; linarith [le_max_right Ma Mb]
  obtain ⟨MF, hMF⟩ := hS_comp.exists_bound_of_continuousOn hF
  have hMF_nn : 0 ≤ MF :=
    le_trans (norm_nonneg _) (hMF (a p_base, p_base) ⟨hp_base, le_rfl, hab p_base hp_base⟩)
  have hunif := hS_comp.uniformContinuousOn_of_continuous hF
  let L : ℝ := 2 * max Ma Mb + 1
  have hL : 0 < L := by
    have hMa_nn : 0 ≤ Ma := le_trans (norm_nonneg _) (hMa p_base hp_base)
    linarith [le_max_left Ma Mb]
  rw [Metric.continuousOn_iff]
  intro p₀ hp₀ ε hε
  obtain ⟨δF, hδF, huc⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (3 * L)) (by positivity)
  obtain ⟨δa, hδa, hua⟩ :=
    Metric.continuousOn_iff.mp ha p₀ hp₀ (ε / (3 * (MF + 1))) (by positivity)
  obtain ⟨δb, hδb, hub⟩ :=
    Metric.continuousOn_iff.mp hb p₀ hp₀ (ε / (3 * (MF + 1))) (by positivity)
  refine ⟨min δF (min δa δb), lt_min hδF (lt_min hδa hδb), fun p hp hdist => ?_⟩
  have hdistF : dist p p₀ < δF := lt_of_lt_of_le hdist (min_le_left _ _)
  have hda : |a p - a p₀| < ε / (3 * (MF + 1)) := by
    simpa [Real.dist_eq] using
      hua p hp (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _)))
  have hdb : |b p - b p₀| < ε / (3 * (MF + 1)) := by
    simpa [Real.dist_eq] using
      hub p hp (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _)))
  let lo : ℝ := max (a p) (a p₀)
  let hi : ℝ := min (b p) (b p₀)
  have hint_p : ∀ u₁ u₂ : ℝ, a p ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ b p →
      IntervalIntegrable (fun v => F v p) volume u₁ u₂ := fun u₁ u₂ h1 h2 h3 =>
    (hF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun v hv => by
        rw [uIcc_of_le h2] at hv
        exact ⟨hp, h1.trans hv.1, hv.2.trans h3⟩)).intervalIntegrable
  have hint_p0 : ∀ u₁ u₂ : ℝ, a p₀ ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ b p₀ →
      IntervalIntegrable (fun v => F v p₀) volume u₁ u₂ := fun u₁ u₂ h1 h2 h3 =>
    (hF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun v hv => by
        rw [uIcc_of_le h2] at hv
        exact ⟨hp₀, h1.trans hv.1, hv.2.trans h3⟩)).intervalIntegrable
  rw [Real.dist_eq]
  by_cases hoh : lo ≤ hi
  · have hsp1 : ∫ v in a p..b p, F v p =
        (∫ v in a p..lo, F v p) + (∫ v in lo..hi, F v p) + (∫ v in hi..b p, F v p) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_p (a p) lo le_rfl (le_max_left _ _) (hoh.trans (min_le_left _ _)))
        (hint_p lo hi (le_max_left _ _) hoh (min_le_left _ _))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_p (a p) hi le_rfl ((le_max_left _ _).trans hoh) (min_le_left _ _))
        (hint_p hi (b p) ((le_max_left _ _).trans hoh) (min_le_left _ _) le_rfl)
      linarith
    have hsp0 : ∫ v in a p₀..b p₀, F v p₀ =
        (∫ v in a p₀..lo, F v p₀) + (∫ v in lo..hi, F v p₀) +
          (∫ v in hi..b p₀, F v p₀) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_p0 (a p₀) lo le_rfl (le_max_right _ _) (hoh.trans (min_le_right _ _)))
        (hint_p0 lo hi (le_max_right _ _) hoh (min_le_right _ _))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_p0 (a p₀) hi le_rfl ((le_max_right _ _).trans hoh) (min_le_right _ _))
        (hint_p0 hi (b p₀) ((le_max_right _ _).trans hoh) (min_le_right _ _) le_rfl)
      linarith
    have hmid : |∫ v in lo..hi, (F v p - F v p₀)| ≤ ε / 3 := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (3 * L))
        (f := fun v => F v p - F v p₀) (a := lo) (b := hi) fun v hv => by
          rw [uIoc_of_le hoh] at hv
          have hpd : dist (v, p) (v, p₀) < δF := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hdistF
          have huc' := huc (v, p)
            ⟨hp, (le_max_left _ _).trans hv.1.le, hv.2.trans (min_le_left _ _)⟩
            (v, p₀) ⟨hp₀, (le_max_right _ _).trans hv.1.le, hv.2.trans (min_le_right _ _)⟩ hpd
          exact le_of_lt (by simpa [Real.norm_eq_abs, Real.dist_eq] using huc')
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hoh)] at hbd
      have hlen : hi - lo ≤ L := by
        have h1 : |a p| ≤ Ma := by simpa [Real.norm_eq_abs] using hMa p hp
        have h2 : |b p| ≤ Mb := by simpa [Real.norm_eq_abs] using hMb p hp
        have := (abs_le.mp h1).1
        have := (abs_le.mp h2).2
        have := le_max_left Ma Mb
        have := le_max_right Ma Mb
        have := le_max_left (a p) (a p₀)
        have := min_le_left (b p) (b p₀)
        dsimp only [L]; linarith
      calc
        |∫ v in lo..hi, (F v p - F v p₀)| ≤ ε / (3 * L) * (hi - lo) := hbd
        _ ≤ ε / (3 * L) * L := mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = ε / 3 := by field_simp
    have hleft : |(∫ v in a p..lo, F v p) - (∫ v in a p₀..lo, F v p₀)| < ε / 3 := by
      rcases le_total (a p) (a p₀) with ha_le | ha_le
      · have hlo : lo = a p₀ := max_eq_right ha_le
        rw [hlo, intervalIntegral.integral_same, sub_zero]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := MF)
          (f := fun v => F v p) (a := a p) (b := a p₀) fun v hv => by
            rw [uIoc_of_le ha_le] at hv
            exact hMF (v, p) ⟨hp, hv.1.le, hv.2.trans (hlo ▸ hoh.trans (min_le_left _ _))⟩
        rw [Real.norm_eq_abs, abs_sub_comm] at hbd
        calc
          |∫ v in a p..a p₀, F v p| ≤ MF * |a p - a p₀| := hbd
          _ ≤ (MF + 1) * |a p - a p₀| := by nlinarith [abs_nonneg (a p - a p₀)]
          _ < (MF + 1) * (ε / (3 * (MF + 1))) := mul_lt_mul_of_pos_left hda (by positivity)
          _ = ε / 3 := by field_simp
      · have hlo : lo = a p := max_eq_left ha_le
        rw [hlo, intervalIntegral.integral_same, zero_sub, abs_neg]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := MF)
          (f := fun v => F v p₀) (a := a p₀) (b := a p) fun v hv => by
            rw [uIoc_of_le ha_le] at hv
            exact hMF (v, p₀) ⟨hp₀, hv.1.le, hv.2.trans (hlo ▸ hoh.trans (min_le_right _ _))⟩
        rw [Real.norm_eq_abs] at hbd
        calc
          |∫ v in a p₀..a p, F v p₀| ≤ MF * |a p - a p₀| := hbd
          _ ≤ (MF + 1) * |a p - a p₀| := by nlinarith [abs_nonneg (a p - a p₀)]
          _ < (MF + 1) * (ε / (3 * (MF + 1))) := mul_lt_mul_of_pos_left hda (by positivity)
          _ = ε / 3 := by field_simp
    have hright : |(∫ v in hi..b p, F v p) - (∫ v in hi..b p₀, F v p₀)| < ε / 3 := by
      rcases le_total (b p) (b p₀) with hb_le | hb_le
      · have hhi : hi = b p := min_eq_left hb_le
        rw [hhi, intervalIntegral.integral_same, zero_sub, abs_neg]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := MF)
          (f := fun v => F v p₀) (a := b p) (b := b p₀) fun v hv => by
            rw [uIoc_of_le hb_le] at hv
            exact hMF (v, p₀) ⟨hp₀, ((le_max_right _ _).trans (hhi ▸ hoh)).trans hv.1.le, hv.2⟩
        rw [Real.norm_eq_abs, abs_sub_comm] at hbd
        calc
          |∫ v in b p..b p₀, F v p₀| ≤ MF * |b p - b p₀| := hbd
          _ ≤ (MF + 1) * |b p - b p₀| := by nlinarith [abs_nonneg (b p - b p₀)]
          _ < (MF + 1) * (ε / (3 * (MF + 1))) := mul_lt_mul_of_pos_left hdb (by positivity)
          _ = ε / 3 := by field_simp
      · have hhi : hi = b p₀ := min_eq_right hb_le
        rw [hhi, intervalIntegral.integral_same, sub_zero]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := MF)
          (f := fun v => F v p) (a := b p₀) (b := b p) fun v hv => by
            rw [uIoc_of_le hb_le] at hv
            exact hMF (v, p) ⟨hp, ((le_max_left _ _).trans (hhi ▸ hoh)).trans hv.1.le, hv.2⟩
        rw [Real.norm_eq_abs] at hbd
        calc
          |∫ v in b p₀..b p, F v p| ≤ MF * |b p - b p₀| := hbd
          _ ≤ (MF + 1) * |b p - b p₀| := by nlinarith [abs_nonneg (b p - b p₀)]
          _ < (MF + 1) * (ε / (3 * (MF + 1))) := mul_lt_mul_of_pos_left hdb (by positivity)
          _ = ε / 3 := by field_simp
    have hmid_eq : (∫ v in lo..hi, F v p) - (∫ v in lo..hi, F v p₀) =
        ∫ v in lo..hi, (F v p - F v p₀) :=
      (intervalIntegral.integral_sub
        (hint_p lo hi (le_max_left _ _) hoh (min_le_left _ _))
        (hint_p0 lo hi (le_max_right _ _) hoh (min_le_right _ _))).symm
    rw [hsp1, hsp0]
    have hrearr :
        ((∫ v in a p..lo, F v p) + (∫ v in lo..hi, F v p) + (∫ v in hi..b p, F v p)) -
        ((∫ v in a p₀..lo, F v p₀) + (∫ v in lo..hi, F v p₀) + (∫ v in hi..b p₀, F v p₀)) =
        ((∫ v in a p..lo, F v p) - (∫ v in a p₀..lo, F v p₀)) +
        ((∫ v in lo..hi, F v p) - (∫ v in lo..hi, F v p₀)) +
        ((∫ v in hi..b p, F v p) - (∫ v in hi..b p₀, F v p₀)) := by ring
    rw [hrearr]
    calc
      |((∫ v in a p..lo, F v p) - (∫ v in a p₀..lo, F v p₀)) +
          ((∫ v in lo..hi, F v p) - (∫ v in lo..hi, F v p₀)) +
          ((∫ v in hi..b p, F v p) - (∫ v in hi..b p₀, F v p₀))|
          ≤ |((∫ v in a p..lo, F v p) - (∫ v in a p₀..lo, F v p₀)) +
              ((∫ v in lo..hi, F v p) - (∫ v in lo..hi, F v p₀))| +
            |(∫ v in hi..b p, F v p) - (∫ v in hi..b p₀, F v p₀)| := abs_add_le _ _
      _ ≤ |(∫ v in a p..lo, F v p) - (∫ v in a p₀..lo, F v p₀)| +
            |(∫ v in lo..hi, F v p) - (∫ v in lo..hi, F v p₀)| +
            |(∫ v in hi..b p, F v p) - (∫ v in hi..b p₀, F v p₀)| := by
            gcongr; exact abs_add_le _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by rw [hmid_eq]; linarith
      _ = ε := by ring
  · have hhi_lt : hi < lo := not_le.mp hoh
    have hbd1 : |∫ v in a p..b p, F v p| ≤ MF * (b p - a p) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := MF)
        (f := fun v => F v p) (a := a p) (b := b p) fun v hv => by
          rw [uIoc_of_le (hab p hp)] at hv
          exact hMF (v, p) ⟨hp, hv.1.le, hv.2⟩
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hab p hp))] using h
    have hbd0 : |∫ v in a p₀..b p₀, F v p₀| ≤ MF * (b p₀ - a p₀) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := MF)
        (f := fun v => F v p₀) (a := a p₀) (b := b p₀) fun v hv => by
          rw [uIoc_of_le (hab p₀ hp₀)] at hv
          exact hMF (v, p₀) ⟨hp₀, hv.1.le, hv.2⟩
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hab p₀ hp₀))] using h
    have hsum_bd : |a p - a p₀| + |b p - b p₀| < 2 * ε / (3 * (MF + 1)) := by
      have hsum : ε / (3 * (MF + 1)) + ε / (3 * (MF + 1)) = 2 * ε / (3 * (MF + 1)) := by ring
      linarith
    have htight : (b p - a p) + (b p₀ - a p₀) ≤ |a p - a p₀| + |b p - b p₀| := by
      have h_abs_a := abs_le.mp (le_rfl : |a p - a p₀| ≤ |a p - a p₀|)
      have h_abs_b := abs_le.mp (le_rfl : |b p - b p₀| ≤ |b p - b p₀|)
      have hmlt : min (b p) (b p₀) < max (a p) (a p₀) := hhi_lt
      rw [min_lt_iff] at hmlt
      rcases hmlt with h1 | h1
      · rw [lt_max_iff] at h1
        rcases h1 with h2 | h2 <;> linarith [hab p hp, hab p₀ hp₀]
      · rw [lt_max_iff] at h1
        rcases h1 with h2 | h2 <;> linarith [hab p hp, hab p₀ hp₀]
    calc
      |(∫ v in a p..b p, F v p) - (∫ v in a p₀..b p₀, F v p₀)|
          ≤ |∫ v in a p..b p, F v p| + |∫ v in a p₀..b p₀, F v p₀| := abs_sub _ _
      _ ≤ MF * ((b p - a p) + (b p₀ - a p₀)) := by linarith
      _ ≤ MF * (|a p - a p₀| + |b p - b p₀|) := mul_le_mul_of_nonneg_left htight hMF_nn
      _ ≤ (MF + 1) * (|a p - a p₀| + |b p - b p₀|) := by
          nlinarith [abs_nonneg (a p - a p₀), abs_nonneg (b p - b p₀)]
      _ < (MF + 1) * (2 * ε / (3 * (MF + 1))) := mul_lt_mul_of_pos_left hsum_bd (by positivity)
      _ = 2 * ε / 3 := by field_simp
      _ < ε := by linarith

private lemma cOp_continuousOn {m : Model ι} {Q : Program ι} (hQ : Admissible m Q) {T : ℝ}
    (hT : 0 ≤ T) {Z : ι → ℝ → ℝ → ℝ} (hZ : IsContTri T Z) (g : ι) :
    ContinuousOn (fun p : ℝ × ℝ => cOp m Q.rate Z g p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T} := by
  let Tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}
  have hlam_cont : ContinuousOn (fun r => lamUOfZ m Z g r) (Icc 0 T) := by
    unfold lamUOfZ
    refine continuousOn_finsetSum _ fun j _ => ?_
    have hf1 : Continuous (fun r : ℝ => ((0 : ℝ), r)) := continuous_const.prodMk continuous_id
    have hf2 : Continuous (fun r : ℝ => (r, r)) := continuous_id.prodMk continuous_id
    exact (continuousOn_const.mul ((hZ j).comp (s := Icc 0 T) hf1.continuousOn
      (fun r hr => ⟨le_rfl, hr.1, hr.2⟩))).add
      (continuousOn_const.mul ((hZ j).comp (s := Icc 0 T) hf2.continuousOn
        (fun r hr => ⟨hr.1, le_rfl, hr.2⟩)))
  have hexpArg_cont : ContinuousOn (fun p : ℝ × ℝ => expArgOfZ m Z g p.1 p.2) Tri := by
    unfold expArgOfZ
    refine continuousOn_finsetSum _ fun j _ => ?_
    have hf01 : Continuous (fun p : ℝ × ℝ => ((0 : ℝ), p.1)) :=
      continuous_const.prodMk continuous_fst
    have hf11 : Continuous (fun p : ℝ × ℝ => (p.1, p.1)) := continuous_fst.prodMk continuous_fst
    have hf02 : Continuous (fun p : ℝ × ℝ => ((0 : ℝ), p.2)) :=
      continuous_const.prodMk continuous_snd
    have hf22 : Continuous (fun p : ℝ × ℝ => (p.2, p.2)) := continuous_snd.prodMk continuous_snd
    split_ifs
    · refine (((continuousOn_const.mul ((hZ j).comp (s := Tri) hf01.continuousOn
          (fun p hp => ⟨le_rfl, hp.1, hp.2.1.trans hp.2.2⟩))).add
        (continuousOn_const.mul ((hZ j).comp (s := Tri) hf11.continuousOn
          (fun p hp => ⟨hp.1, le_rfl, hp.2.1.trans hp.2.2⟩)))).add
        (continuousOn_const.mul ((hZ j).comp (s := Tri) hf02.continuousOn
          (fun p hp => ⟨le_rfl, hp.1.trans hp.2.1, hp.2.2⟩)))).add
        (continuousOn_const.mul ((hZ j).comp (s := Tri) hf22.continuousOn
          (fun p hp => ⟨hp.1.trans hp.2.1, le_rfl, hp.2.2⟩)))
    · refine (((continuousOn_const.mul (hZ j)).add
        (continuousOn_const.mul ((hZ j).comp (s := Tri) hf11.continuousOn
          (fun p hp => ⟨hp.1, le_rfl, hp.2.1.trans hp.2.2⟩)))).add
        (continuousOn_const.mul ((hZ j).comp (s := Tri) hf02.continuousOn
          (fun p hp => ⟨le_rfl, hp.1.trans hp.2.1, hp.2.2⟩)))).add
        (continuousOn_const.mul ((hZ j).comp (s := Tri) hf22.continuousOn
          (fun p hp => ⟨hp.1.trans hp.2.1, le_rfl, hp.2.2⟩)))
  have h1 : ContinuousOn
      (fun p : ℝ × ℝ => (m.size g - doses (Q.rate g) p.2) * Real.exp (-lamUOfZ m Z g p.2)) Tri :=
    (continuousOn_const.sub ((doses_continuousOn (fun r _ => (hQ.integrable g).intervalIntegrable)
      hT).comp (s := Tri) continuous_snd.continuousOn
      (fun p hp => ⟨hp.1.trans hp.2.1, hp.2.2⟩))).mul
      ((Real.continuous_exp.comp continuous_neg).comp_continuousOn
        (hlam_cont.comp (s := Tri) continuous_snd.continuousOn
          (fun p hp => ⟨hp.1.trans hp.2.1, hp.2.2⟩)))
  have h2 : ContinuousOn
      (fun p : ℝ × ℝ => ∫ τ in p.1..p.2, Q.rate g τ * Real.exp (-lamUOfZ m Z g τ)) Tri := by
    have hint : IntervalIntegrable
        (fun τ => Q.rate g τ * Real.exp (-lamUOfZ m Z g τ)) volume 0 T := by
      have hc_e : ContinuousOn (fun τ => Real.exp (-lamUOfZ m Z g τ)) (uIcc 0 T) := by
        rw [uIcc_of_le hT]
        exact (Real.continuous_exp.comp continuous_neg).comp_continuousOn hlam_cont
      exact (hQ.integrable g).intervalIntegrable.mul_continuousOn hc_e
    have hprim : ContinuousOn
        (fun r => ∫ τ in (0 : ℝ)..r, Q.rate g τ * Real.exp (-lamUOfZ m Z g τ)) (Icc 0 T) := by
      simpa only [uIcc_of_le hT] using
        intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    have hdiff : ContinuousOn
        (fun p : ℝ × ℝ =>
          (∫ τ in (0 : ℝ)..p.2, Q.rate g τ * Real.exp (-lamUOfZ m Z g τ)) -
          (∫ τ in (0 : ℝ)..p.1, Q.rate g τ * Real.exp (-lamUOfZ m Z g τ))) Tri :=
      (hprim.comp (s := Tri) continuous_snd.continuousOn
        (fun p hp => ⟨hp.1.trans hp.2.1, hp.2.2⟩)).sub
        (hprim.comp (s := Tri) continuous_fst.continuousOn
          (fun p hp => ⟨hp.1, hp.2.1.trans hp.2.2⟩))
    refine hdiff.congr fun p hp => ?_
    have h01 := hint.mono_set
      (by rw [uIcc_of_le hp.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl (hp.2.1.trans hp.2.2))
    have h12 := hint.mono_set
      (by rw [uIcc_of_le hp.2.1, uIcc_of_le hT]; exact Icc_subset_Icc hp.1 hp.2.2)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h01 h12
    linarith
  have h3 : ContinuousOn
      (fun p : ℝ × ℝ => ∫ τ in (0 : ℝ)..p.1, Q.rate g τ * Real.exp (-expArgOfZ m Z g τ p.1)) Tri :=
    (cOp_int3_continuousOn hQ hT g hexpArg_cont).comp (s := Tri) continuous_fst.continuousOn
      (fun p hp => ⟨hp.1, hp.2.1.trans hp.2.2⟩)
  unfold cOp
  exact continuousOn_const.sub (continuousOn_const.mul ((h1.add h2).add h3))

private lemma continuousOn_psiOp_kernel {T : ℝ} (hT : 0 ≤ T) (kU kV I₀ : ℝ)
    {C : ℝ × ℝ → ℝ}
    (hC : ContinuousOn C {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}) :
    ContinuousOn (fun p : ℝ × ℝ =>
      (∫ v in (0 : ℝ)..p.2, Real.exp (kU * v) * I₀) +
      (∫ v in p.1..p.2, Real.exp (kU * v) * C (0, p.2 - v)) +
      (∫ v in (0 : ℝ)..p.1, (Real.exp (kU * v) - Real.exp (kV * v)) * C (0, p.2 - v)) +
      (∫ v in (0 : ℝ)..p.1, Real.exp (kV * v) * C (p.1 - v, p.2 - v)))
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T} := by
  let Tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}
  have ht1 : ContinuousOn
      (fun p : ℝ × ℝ => ∫ v in (0 : ℝ)..p.2, Real.exp (kU * v) * I₀) Tri := by
    have hc : Continuous (fun t => ∫ v in (0 : ℝ)..t, Real.exp (kU * v) * I₀) :=
      intervalIntegral.continuous_primitive (fun a b =>
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).intervalIntegrable a b) 0
    exact hc.continuousOn.comp continuous_snd.continuousOn (fun _ _ => mem_univ _)
  have hTri_comp : IsCompact Tri := by
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_
      (fun p hp => ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩)
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have hp0 : ((0 : ℝ), (0 : ℝ)) ∈ Tri := ⟨le_rfl, le_rfl, hT⟩
  have hmap0 : Continuous (fun q : ℝ × (ℝ × ℝ) => ((0 : ℝ), q.2.2 - q.1)) :=
    continuous_const.prodMk ((continuous_snd.comp continuous_snd).sub continuous_fst)
  have hmap1 : Continuous (fun q : ℝ × (ℝ × ℝ) => (q.2.1 - q.1, q.2.2 - q.1)) :=
    ((continuous_fst.comp continuous_snd).sub continuous_fst).prodMk
      ((continuous_snd.comp continuous_snd).sub continuous_fst)
  have ht2 : ContinuousOn
      (fun p : ℝ × ℝ => ∫ v in p.1..p.2, Real.exp (kU * v) * C (0, p.2 - v)) Tri := by
    refine continuousOn_parametric_intervalIntegral
      (a := Prod.fst) (b := Prod.snd)
      (F := fun v p => Real.exp (kU * v) * C (0, p.2 - v))
      hTri_comp hp0 continuousOn_fst continuousOn_snd (fun p hp => hp.2.1) ?_
    let S₂ := {q : ℝ × (ℝ × ℝ) | q.2 ∈ Tri ∧ q.2.1 ≤ q.1 ∧ q.1 ≤ q.2.2}
    have he : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Real.exp (kU * q.1)) S₂ :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn
    have hc : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => C (0, q.2.2 - q.1)) S₂ :=
      hC.comp hmap0.continuousOn
        (fun q hq => ⟨le_rfl, by linarith [hq.2.2], by linarith [hq.1.1, hq.1.2.2, hq.2.1]⟩)
    exact he.mul hc
  have ht3 : ContinuousOn
      (fun p : ℝ × ℝ => ∫ v in (0 : ℝ)..p.1,
        (Real.exp (kU * v) - Real.exp (kV * v)) * C (0, p.2 - v)) Tri := by
    refine continuousOn_parametric_intervalIntegral
      (a := fun _ => (0 : ℝ)) (b := Prod.fst)
      (F := fun v p => (Real.exp (kU * v) - Real.exp (kV * v)) * C (0, p.2 - v))
      hTri_comp hp0 continuousOn_const continuousOn_fst (fun p hp => hp.1) ?_
    let S₃ := {q : ℝ × (ℝ × ℝ) | q.2 ∈ Tri ∧ 0 ≤ q.1 ∧ q.1 ≤ q.2.1}
    have he : ContinuousOn
        (fun q : ℝ × (ℝ × ℝ) => Real.exp (kU * q.1) - Real.exp (kV * q.1)) S₃ :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).continuousOn
    have hc : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => C (0, q.2.2 - q.1)) S₃ :=
      hC.comp hmap0.continuousOn
        (fun q hq => ⟨le_rfl, by linarith [hq.1.2.1, hq.2.2], by linarith [hq.1.2.2, hq.2.1]⟩)
    exact he.mul hc
  have ht4 : ContinuousOn
      (fun p : ℝ × ℝ => ∫ v in (0 : ℝ)..p.1, Real.exp (kV * v) * C (p.1 - v, p.2 - v)) Tri := by
    refine continuousOn_parametric_intervalIntegral
      (a := fun _ => (0 : ℝ)) (b := Prod.fst)
      (F := fun v p => Real.exp (kV * v) * C (p.1 - v, p.2 - v))
      hTri_comp hp0 continuousOn_const continuousOn_fst (fun p hp => hp.1) ?_
    let S₄ := {q : ℝ × (ℝ × ℝ) | q.2 ∈ Tri ∧ 0 ≤ q.1 ∧ q.1 ≤ q.2.1}
    have he : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Real.exp (kV * q.1)) S₄ :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn
    have hc : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => C (q.2.1 - q.1, q.2.2 - q.1)) S₄ :=
      hC.comp hmap1.continuousOn
        (fun q hq => ⟨by linarith [hq.2.2], by linarith [hq.1.2.1],
          by linarith [hq.1.2.2, hq.2.1]⟩)
    exact he.mul hc
  exact ((ht1.add ht2).add ht3).add ht4

private lemma psiOp_isContTri {m : Model ι} {Q : Program ι} (hQ : Admissible m Q) {T : ℝ}
    (hT : 0 ≤ T) {Z : ι → ℝ → ℝ → ℝ} (hZ : IsContTri T Z) :
    IsContTri T (psiOp m Q.rate Z) := fun g =>
  continuousOn_psiOp_kernel hT (-m.muU g) (-m.muV g) (m.initialI g) (cOp_continuousOn hQ hT hZ g)

private lemma cOp_mono_Z {m : Model ι} (hm : m.Valid) {Q : Program ι} (hQ : Admissible m Q)
    {T : ℝ} {Z₁ Z₂ : ι → ℝ → ℝ → ℝ}
    (hZ₁ : IsContTri T Z₁) (hZ₂ : IsContTri T Z₂)
    (hle : ∀ j a b, 0 ≤ a → a ≤ b → b ≤ T → Z₁ j a b ≤ Z₂ j a b)
    (g : ι) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂T : r₂ ≤ T) :
    cOp m Q.rate Z₁ g r₁ r₂ ≤ cOp m Q.rate Z₂ g r₁ r₂ := by
  have hratio_nn : 0 ≤ m.initialS g / m.size g :=
    div_nonneg (hm.initial g).1 (model_size_nonneg hm g)
  have hrem_nn : 0 ≤ m.size g - doses (Q.rate g) r₂ :=
    sub_nonneg.mpr (hQ.groupCap g r₂ (hr₁.trans hr₁₂))
  have h1 : (m.size g - doses (Q.rate g) r₂) * Real.exp (-lamUOfZ m Z₂ g r₂) ≤
      (m.size g - doses (Q.rate g) r₂) * Real.exp (-lamUOfZ m Z₁ g r₂) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (lamUOfZ_mono hm hle g (hr₁.trans hr₁₂) hr₂T))) hrem_nn
  have hlam_cont : ∀ Z, IsContTri T Z →
      ContinuousOn (fun τ => Real.exp (-lamUOfZ m Z g τ)) (uIcc r₁ r₂) := fun Z hZ => by
    rw [uIcc_of_le hr₁₂]
    refine (Real.continuous_exp.comp continuous_neg).comp_continuousOn ?_
    unfold lamUOfZ
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact (continuousOn_const.mul ((hZ j).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun τ (hτ : τ ∈ Icc r₁ r₂) => ⟨le_rfl, hr₁.trans hτ.1, hτ.2.trans hr₂T⟩))).add
      (continuousOn_const.mul ((hZ j).comp (continuous_id.prodMk continuous_id).continuousOn
        (fun τ (hτ : τ ∈ Icc r₁ r₂) => ⟨hr₁.trans hτ.1, le_rfl, hτ.2.trans hr₂T⟩)))
  have h2 : ∫ τ in r₁..r₂, Q.rate g τ * Real.exp (-lamUOfZ m Z₂ g τ) ≤
      ∫ τ in r₁..r₂, Q.rate g τ * Real.exp (-lamUOfZ m Z₁ g τ) :=
    intervalIntegral.integral_mono_on hr₁₂
      ((hQ.integrable g).intervalIntegrable.mul_continuousOn (hlam_cont Z₂ hZ₂))
      ((hQ.integrable g).intervalIntegrable.mul_continuousOn (hlam_cont Z₁ hZ₁))
      fun τ hτ => mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (lamUOfZ_mono hm hle g (hr₁.trans hτ.1)
          (hτ.2.trans hr₂T))))
        (hQ.nonneg g τ (hr₁.trans hτ.1))
  have hexp_cont : ∀ Z, IsContTri T Z →
      ContinuousOn (fun τ => Real.exp (-expArgOfZ m Z g τ r₁)) (uIcc 0 r₁) := fun Z hZ => by
    rw [uIcc_of_le hr₁]
    refine (Real.continuous_exp.comp continuous_neg).comp_continuousOn ?_
    unfold expArgOfZ
    refine continuousOn_finsetSum _ fun j _ => ?_
    split_ifs
    · refine (((continuousOn_const.mul ((hZ j).comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun τ (hτ : τ ∈ Icc 0 r₁) => ⟨le_rfl, hτ.1, (hτ.2.trans hr₁₂).trans hr₂T⟩))).add
        (continuousOn_const.mul ((hZ j).comp (continuous_id.prodMk continuous_id).continuousOn
          (fun τ (hτ : τ ∈ Icc 0 r₁) => ⟨hτ.1, le_rfl, (hτ.2.trans hr₁₂).trans hr₂T⟩)))).add
        continuousOn_const).add continuousOn_const
    · refine (((continuousOn_const.mul ((hZ j).comp
          (continuous_id.prodMk continuous_const).continuousOn
          (fun τ (hτ : τ ∈ Icc 0 r₁) => ⟨hτ.1, hτ.2, hr₁₂.trans hr₂T⟩))).add
        (continuousOn_const.mul ((hZ j).comp (continuous_id.prodMk continuous_id).continuousOn
          (fun τ (hτ : τ ∈ Icc 0 r₁) => ⟨hτ.1, le_rfl, (hτ.2.trans hr₁₂).trans hr₂T⟩)))).add
        continuousOn_const).add continuousOn_const
  have h3 : ∫ τ in (0 : ℝ)..r₁, Q.rate g τ * Real.exp (-expArgOfZ m Z₂ g τ r₁) ≤
      ∫ τ in (0 : ℝ)..r₁, Q.rate g τ * Real.exp (-expArgOfZ m Z₁ g τ r₁) :=
    intervalIntegral.integral_mono_on hr₁
      ((hQ.integrable g).intervalIntegrable.mul_continuousOn (hexp_cont Z₂ hZ₂))
      ((hQ.integrable g).intervalIntegrable.mul_continuousOn (hexp_cont Z₁ hZ₁))
      fun τ hτ => mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (expArgOfZ_mono hm hle g hτ.1 hτ.2 (hr₁₂.trans hr₂T))))
        (hQ.nonneg g τ hτ.1)
  unfold cOp
  nlinarith

private lemma psiOp_mono_Z {m : Model ι} (hm : m.Valid) {Q : Program ι} (hQ : Admissible m Q)
    {T : ℝ} (hT : 0 ≤ T) {Z₁ Z₂ : ι → ℝ → ℝ → ℝ}
    (hZ₁ : IsContTri T Z₁) (hZ₂ : IsContTri T Z₂)
    (hle : ∀ j a b, 0 ≤ a → a ≤ b → b ≤ T → Z₁ j a b ≤ Z₂ j a b)
    (g : ι) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    psiOp m Q.rate Z₁ g s t ≤ psiOp m Q.rate Z₂ g s t := by
  have hmu : m.muU g ≤ m.muV g := (hm.removal g).2
  have hc1 := cOp_continuousOn hQ hT hZ₁ g
  have hc2 := cOp_continuousOn hQ hT hZ₂ g
  have h2 : ∫ v in s..t, Real.exp (-m.muU g * v) * cOp m Q.rate Z₁ g 0 (t - v) ≤
      ∫ v in s..t, Real.exp (-m.muU g * v) * cOp m Q.rate Z₂ g 0 (t - v) := by
    refine intervalIntegral.integral_mono_on hst ?_ ?_ fun v hv =>
      mul_le_mul_of_nonneg_left
        (cOp_mono_Z hm hQ hZ₁ hZ₂ hle g le_rfl (by linarith [hv.2])
          (by linarith [hv.1, hs, htT]))
        (Real.exp_pos _).le
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hc1.comp (continuous_const.prodMk (continuous_sub_id t)).continuousOn
          (fun v hv => by
            rw [uIcc_of_le hst] at hv
            exact ⟨le_rfl, by linarith [hv.2], by linarith [hv.1, hs, htT]⟩))).intervalIntegrable
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hc2.comp (continuous_const.prodMk (continuous_sub_id t)).continuousOn
          (fun v hv => by
            rw [uIcc_of_le hst] at hv
            exact ⟨le_rfl, by linarith [hv.2], by linarith [hv.1, hs, htT]⟩))).intervalIntegrable
  have h3 : ∫ v in (0 : ℝ)..s,
      (Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v)) * cOp m Q.rate Z₁ g 0 (t - v) ≤
      ∫ v in (0 : ℝ)..s,
      (Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v)) * cOp m Q.rate Z₂ g 0 (t - v) := by
    refine intervalIntegral.integral_mono_on hs ?_ ?_ fun v hv =>
      mul_le_mul_of_nonneg_left
        (cOp_mono_Z hm hQ hZ₁ hZ₂ hle g le_rfl (by linarith [hv.2, hst])
          (by linarith [hv.1, htT]))
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hv.1, hmu])))
    · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.mul
        (hc1.comp (continuous_const.prodMk (continuous_sub_id t)).continuousOn
          (fun v hv => by
            rw [uIcc_of_le hs] at hv
            exact ⟨le_rfl, by linarith [hv.2, hst], by linarith [hv.1, htT]⟩))).intervalIntegrable
    · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.mul
        (hc2.comp (continuous_const.prodMk (continuous_sub_id t)).continuousOn
          (fun v hv => by
            rw [uIcc_of_le hs] at hv
            exact ⟨le_rfl, by linarith [hv.2, hst], by linarith [hv.1, htT]⟩))).intervalIntegrable
  have h4 : ∫ v in (0 : ℝ)..s, Real.exp (-m.muV g * v) * cOp m Q.rate Z₁ g (s - v) (t - v) ≤
      ∫ v in (0 : ℝ)..s, Real.exp (-m.muV g * v) * cOp m Q.rate Z₂ g (s - v) (t - v) := by
    refine intervalIntegral.integral_mono_on hs ?_ ?_ fun v hv =>
      mul_le_mul_of_nonneg_left
        (cOp_mono_Z hm hQ hZ₁ hZ₂ hle g (by linarith [hv.2]) (by linarith [hst])
          (by linarith [hv.1, htT]))
        (Real.exp_pos _).le
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hc1.comp ((continuous_sub_id s).prodMk (continuous_sub_id t)).continuousOn
          (fun v hv => by
            rw [uIcc_of_le hs] at hv
            exact ⟨by linarith [hv.2], by linarith [hst],
              by linarith [hv.1, htT]⟩))).intervalIntegrable
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hc2.comp ((continuous_sub_id s).prodMk (continuous_sub_id t)).continuousOn
          (fun v hv => by
            rw [uIcc_of_le hs] at hv
            exact ⟨by linarith [hv.2], by linarith [hst],
              by linarith [hv.1, htT]⟩))).intervalIntegrable
  unfold psiOp
  linarith

private lemma cOp_nonneg {m : Model ι} (hm : m.Valid) {Q : Program ι} (hQ : Admissible m Q)
    {T : ℝ} {Z : ι → ℝ → ℝ → ℝ} (hZ : IsContTri T Z)
    (hnn : ∀ j a b, 0 ≤ a → a ≤ b → b ≤ T → 0 ≤ Z j a b)
    (g : ι) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂T : r₂ ≤ T) :
    0 ≤ cOp m Q.rate Z g r₁ r₂ := by
  have h0 : 0 ≤ cOp m Q.rate (fun _ _ _ => 0) g r₁ r₂ := by
    unfold cOp
    simp only [lamUOfZ, expArgOfZ, mul_zero, add_zero, ite_self, Finset.sum_const_zero,
      neg_zero, Real.exp_zero, mul_one]
    have hsplit : (∫ τ in r₁..r₂, Q.rate g τ) + (∫ τ in (0 : ℝ)..r₁, Q.rate g τ) =
        doses (Q.rate g) r₂ := by
      rw [add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hQ.integrable g).intervalIntegrable (hQ.integrable g).intervalIntegrable
    rw [add_assoc, hsplit]
    by_cases hN0 : m.size g = 0
    · simp [hN0, (hm.initial g).1]
    · have : m.initialS g / m.size g * (m.size g - doses (Q.rate g) r₂ + doses (Q.rate g) r₂) =
          m.initialS g := by field_simp [hN0]; ring
      linarith
  have hZ0 : IsContTri T (fun (_ : ι) (_ _ : ℝ) => (0 : ℝ)) := fun _ => continuousOn_const
  exact h0.trans (cOp_mono_Z hm hQ hZ0 hZ hnn g hr₁ hr₁₂ hr₂T)

private lemma psiOp_nonneg {m : Model ι} (hm : m.Valid) {Q : Program ι} (hQ : Admissible m Q)
    {T : ℝ} (_hT : 0 ≤ T) {Z : ι → ℝ → ℝ → ℝ} (hZ : IsContTri T Z)
    (hnn : ∀ j a b, 0 ≤ a → a ≤ b → b ≤ T → 0 ≤ Z j a b)
    (g : ι) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    0 ≤ psiOp m Q.rate Z g s t := by
  have hmu : m.muU g ≤ m.muV g := (hm.removal g).2
  unfold psiOp
  have h1 : 0 ≤ ∫ v in (0 : ℝ)..t, Real.exp (-m.muU g * v) * m.initialI g :=
    intervalIntegral.integral_nonneg (hs.trans hst) fun v _ =>
      mul_nonneg (Real.exp_pos _).le (hm.initial g).2.1
  have h2 : 0 ≤ ∫ v in s..t, Real.exp (-m.muU g * v) * cOp m Q.rate Z g 0 (t - v) :=
    intervalIntegral.integral_nonneg hst fun v hv =>
      mul_nonneg (Real.exp_pos _).le
        (cOp_nonneg hm hQ hZ hnn g le_rfl (by linarith [hv.2]) (by linarith [hv.1, hs, htT]))
  have h3 : 0 ≤ ∫ v in (0 : ℝ)..s,
      (Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v)) * cOp m Q.rate Z g 0 (t - v) :=
    intervalIntegral.integral_nonneg hs fun v hv =>
      mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hv.1, hmu])))
        (cOp_nonneg hm hQ hZ hnn g le_rfl (by linarith [hv.2, hst]) (by linarith [hv.1, htT]))
  have h4 : 0 ≤ ∫ v in (0 : ℝ)..s, Real.exp (-m.muV g * v) * cOp m Q.rate Z g (s - v) (t - v) :=
    intervalIntegral.integral_nonneg hs fun v hv =>
      mul_nonneg (Real.exp_pos _).le
        (cOp_nonneg hm hQ hZ hnn g (by linarith [hv.2]) (by linarith [hst])
          (by linarith [hv.1, htT]))
  linarith

/-- Bielecki contraction step for `psiOp`: if `|Z₁ - Z₂| ≤ D * exp(α * t)` on the triangle, then
`|psiOp Z₁ - psiOp Z₂| ≤ (1 / 2) * D * exp(α * t)` for sufficiently large `α > 0`. -/
private lemma psiOp_bielecki_contraction {m : Model ι} (hm : m.Valid) {Q : Program ι}
    (hQ : Admissible m Q) {T : ℝ} (hT : 0 ≤ T) :
    ∃ α : ℝ, 0 < α ∧ ∀ {Z₁ Z₂ : ι → ℝ → ℝ → ℝ} {D : ℝ},
      IsContTri T Z₁ → IsContTri T Z₂ →
      (∀ j a b, 0 ≤ a → a ≤ b → b ≤ T → 0 ≤ Z₁ j a b) →
      (∀ j a b, 0 ≤ a → a ≤ b → b ≤ T → 0 ≤ Z₂ j a b) →
      0 ≤ D →
      (∀ j a b, 0 ≤ a → a ≤ b → b ≤ T → |Z₁ j a b - Z₂ j a b| ≤ D * Real.exp (α * b)) →
      ∀ g s t, 0 ≤ s → s ≤ t → t ≤ T →
        |psiOp m Q.rate Z₁ g s t - psiOp m Q.rate Z₂ g s t| ≤
          (1 / 2 : ℝ) * D * Real.exp (α * t) := by
  let Bmax : ℝ := ∑ g : ι, ∑ j : ι, (4 * m.betaUU g j)
  have hBmax_nn : 0 ≤ Bmax := Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun j _ => by
    have hp := hm.protection g j
    have huu : 0 ≤ m.betaUU g j := (hp.1.trans hp.2.1).trans hp.2.2.2.1
    linarith
  let C₀ : ℝ := 2 * Bmax + 1
  have hC₀_pos : 0 < C₀ := by linarith
  refine ⟨4 * C₀, by positivity, fun {Z₁ Z₂ D} hZ₁ hZ₂ hnn₁ hnn₂ hD hdist g s t hs hst htT => ?_⟩
  set α : ℝ := 4 * C₀
  have hα_pos : 0 < α := by positivity
  -- Bound `|lamUOfZ Z₁ - lamUOfZ Z₂|` and `|expArgOfZ Z₁ - expArgOfZ Z₂|` by `Bmax * D * exp(α r)`
  have hlam_diff : ∀ r : ℝ, 0 ≤ r → r ≤ T →
      |lamUOfZ m Z₁ g r - lamUOfZ m Z₂ g r| ≤ Bmax * D * Real.exp (α * r) := by
    intro r hr0 hrT
    unfold lamUOfZ
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum_j : ∑ j : ι, |((m.betaUU g j - m.betaUV g j) * Z₁ j 0 r + m.betaUV g j * Z₁ j r r) -
        ((m.betaUU g j - m.betaUV g j) * Z₂ j 0 r + m.betaUV g j * Z₂ j r r)| ≤
        ∑ j : ι, (4 * m.betaUU g j) * (D * Real.exp (α * r)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hp := hm.protection g j
      have huv : 0 ≤ m.betaUV g j := hp.1.trans hp.2.1
      have h1 : 0 ≤ m.betaUU g j - m.betaUV g j := sub_nonneg.mpr hp.2.2.2.1
      have huu : 0 ≤ m.betaUU g j := huv.trans hp.2.2.2.1
      have hre : ((m.betaUU g j - m.betaUV g j) * Z₁ j 0 r + m.betaUV g j * Z₁ j r r) -
          ((m.betaUU g j - m.betaUV g j) * Z₂ j 0 r + m.betaUV g j * Z₂ j r r) =
          (m.betaUU g j - m.betaUV g j) * (Z₁ j 0 r - Z₂ j 0 r) +
          m.betaUV g j * (Z₁ j r r - Z₂ j r r) := by ring
      rw [hre]
      calc
        |(m.betaUU g j - m.betaUV g j) * (Z₁ j 0 r - Z₂ j 0 r) +
            m.betaUV g j * (Z₁ j r r - Z₂ j r r)|
            ≤ |(m.betaUU g j - m.betaUV g j) * (Z₁ j 0 r - Z₂ j 0 r)| +
              |m.betaUV g j * (Z₁ j r r - Z₂ j r r)| := abs_add_le _ _
        _ = (m.betaUU g j - m.betaUV g j) * |Z₁ j 0 r - Z₂ j 0 r| +
            m.betaUV g j * |Z₁ j r r - Z₂ j r r| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg huv]
        _ ≤ (m.betaUU g j - m.betaUV g j) * (D * Real.exp (α * r)) +
            m.betaUV g j * (D * Real.exp (α * r)) :=
            add_le_add (mul_le_mul_of_nonneg_left (hdist j 0 r le_rfl hr0 hrT) h1)
              (mul_le_mul_of_nonneg_left (hdist j r r hr0 le_rfl hrT) huv)
        _ ≤ (4 * m.betaUU g j) * (D * Real.exp (α * r)) := by
            nlinarith [mul_nonneg hD (Real.exp_pos (α * r)).le]
    rw [← Finset.sum_mul] at hsum_j
    have hle_B : ∑ j : ι, (4 * m.betaUU g j) ≤ Bmax :=
      Finset.single_le_sum (f := fun g' => ∑ j : ι, (4 * m.betaUU g' j))
        (fun g' _ => Finset.sum_nonneg fun j _ => by
          have hp := hm.protection g' j
          linarith [(hp.1.trans hp.2.1).trans hp.2.2.2.1]) (Finset.mem_univ g)
    exact hsum_j.trans (by
      rw [mul_assoc Bmax D]
      exact mul_le_mul_of_nonneg_right hle_B (mul_nonneg hD (Real.exp_pos _).le))
  have hexp_diff : ∀ τ r₁ : ℝ, 0 ≤ τ → τ ≤ r₁ → r₁ ≤ T →
      |expArgOfZ m Z₁ g τ r₁ - expArgOfZ m Z₂ g τ r₁| ≤ Bmax * D * Real.exp (α * r₁) := by
    intro τ r₁ hτ0 hτr hrT
    unfold expArgOfZ
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hexp_mono : Real.exp (α * τ) ≤ Real.exp (α * r₁) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτr hα_pos.le)
    have hsum_j : ∑ j : ι,
        |(if m.betaUV g j - m.betaVV g j ≤ m.betaUU g j - m.betaVU g j then
            ((m.betaUU g j - m.betaVU g j) - (m.betaUV g j - m.betaVV g j)) * Z₁ j 0 τ +
              (m.betaUV g j - m.betaVV g j) * Z₁ j τ τ +
              (m.betaVU g j - m.betaVV g j) * Z₁ j 0 r₁ + m.betaVV g j * Z₁ j r₁ r₁
          else
            ((m.betaUV g j - m.betaVV g j) - (m.betaUU g j - m.betaVU g j)) * Z₁ j τ r₁ +
              (m.betaUU g j - m.betaVU g j) * Z₁ j τ τ +
              (m.betaUU g j - m.betaUV g j) * Z₁ j 0 r₁ + m.betaVV g j * Z₁ j r₁ r₁) -
         (if m.betaUV g j - m.betaVV g j ≤ m.betaUU g j - m.betaVU g j then
            ((m.betaUU g j - m.betaVU g j) - (m.betaUV g j - m.betaVV g j)) * Z₂ j 0 τ +
              (m.betaUV g j - m.betaVV g j) * Z₂ j τ τ +
              (m.betaVU g j - m.betaVV g j) * Z₂ j 0 r₁ + m.betaVV g j * Z₂ j r₁ r₁
          else
            ((m.betaUV g j - m.betaVV g j) - (m.betaUU g j - m.betaVU g j)) * Z₂ j τ r₁ +
              (m.betaUU g j - m.betaVU g j) * Z₂ j τ τ +
              (m.betaUU g j - m.betaUV g j) * Z₂ j 0 r₁ + m.betaVV g j * Z₂ j r₁ r₁)| ≤
        ∑ j : ι, (4 * m.betaUU g j) * (D * Real.exp (α * r₁)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hp := hm.protection g j
      have hvv : 0 ≤ m.betaVV g j := hp.1
      have huv_vv : 0 ≤ m.betaUV g j - m.betaVV g j := sub_nonneg.mpr hp.2.1
      have hvu_vv : 0 ≤ m.betaVU g j - m.betaVV g j := sub_nonneg.mpr hp.2.2.1
      have huu_uv : 0 ≤ m.betaUU g j - m.betaUV g j := sub_nonneg.mpr hp.2.2.2.1
      have huu_vu : 0 ≤ m.betaUU g j - m.betaVU g j := sub_nonneg.mpr hp.2.2.2.2
      have h1 : |Z₁ j 0 τ - Z₂ j 0 τ| ≤ D * Real.exp (α * r₁) :=
        (hdist j 0 τ le_rfl hτ0 (hτr.trans hrT)).trans (mul_le_mul_of_nonneg_left hexp_mono hD)
      have h2 : |Z₁ j τ τ - Z₂ j τ τ| ≤ D * Real.exp (α * r₁) :=
        (hdist j τ τ hτ0 le_rfl (hτr.trans hrT)).trans (mul_le_mul_of_nonneg_left hexp_mono hD)
      have h3 : |Z₁ j 0 r₁ - Z₂ j 0 r₁| ≤ D * Real.exp (α * r₁) :=
        hdist j 0 r₁ le_rfl (hτ0.trans hτr) hrT
      have h4 : |Z₁ j r₁ r₁ - Z₂ j r₁ r₁| ≤ D * Real.exp (α * r₁) :=
        hdist j r₁ r₁ (hτ0.trans hτr) le_rfl hrT
      have h5 : |Z₁ j τ r₁ - Z₂ j τ r₁| ≤ D * Real.exp (α * r₁) :=
        hdist j τ r₁ hτ0 hτr hrT
      split_ifs with h
      · have hd : 0 ≤ (m.betaUU g j - m.betaVU g j) - (m.betaUV g j - m.betaVV g j) :=
          sub_nonneg.mpr h
        have hre :
            (((m.betaUU g j - m.betaVU g j) - (m.betaUV g j - m.betaVV g j)) * Z₁ j 0 τ +
              (m.betaUV g j - m.betaVV g j) * Z₁ j τ τ +
              (m.betaVU g j - m.betaVV g j) * Z₁ j 0 r₁ + m.betaVV g j * Z₁ j r₁ r₁) -
            (((m.betaUU g j - m.betaVU g j) - (m.betaUV g j - m.betaVV g j)) * Z₂ j 0 τ +
              (m.betaUV g j - m.betaVV g j) * Z₂ j τ τ +
              (m.betaVU g j - m.betaVV g j) * Z₂ j 0 r₁ + m.betaVV g j * Z₂ j r₁ r₁) =
            ((m.betaUU g j - m.betaVU g j) - (m.betaUV g j - m.betaVV g j)) *
              (Z₁ j 0 τ - Z₂ j 0 τ) +
              (m.betaUV g j - m.betaVV g j) * (Z₁ j τ τ - Z₂ j τ τ) +
              (m.betaVU g j - m.betaVV g j) * (Z₁ j 0 r₁ - Z₂ j 0 r₁) +
              m.betaVV g j * (Z₁ j r₁ r₁ - Z₂ j r₁ r₁) := by ring
        rw [hre]
        have htri : |((m.betaUU g j - m.betaVU g j) - (m.betaUV g j - m.betaVV g j)) *
              (Z₁ j 0 τ - Z₂ j 0 τ) + (m.betaUV g j - m.betaVV g j) * (Z₁ j τ τ - Z₂ j τ τ) +
              (m.betaVU g j - m.betaVV g j) * (Z₁ j 0 r₁ - Z₂ j 0 r₁) +
              m.betaVV g j * (Z₁ j r₁ r₁ - Z₂ j r₁ r₁)| ≤
            ((m.betaUU g j - m.betaVU g j) - (m.betaUV g j - m.betaVV g j)) *
              |Z₁ j 0 τ - Z₂ j 0 τ| + (m.betaUV g j - m.betaVV g j) * |Z₁ j τ τ - Z₂ j τ τ| +
              (m.betaVU g j - m.betaVV g j) * |Z₁ j 0 r₁ - Z₂ j 0 r₁| +
              m.betaVV g j * |Z₁ j r₁ r₁ - Z₂ j r₁ r₁| := by
          have ha1 := abs_add_le
            (((m.betaUU g j - m.betaVU g j) - (m.betaUV g j - m.betaVV g j)) *
              (Z₁ j 0 τ - Z₂ j 0 τ) +
              (m.betaUV g j - m.betaVV g j) * (Z₁ j τ τ - Z₂ j τ τ) +
              (m.betaVU g j - m.betaVV g j) * (Z₁ j 0 r₁ - Z₂ j 0 r₁))
            (m.betaVV g j * (Z₁ j r₁ r₁ - Z₂ j r₁ r₁))
          have ha2 := abs_add_le
            (((m.betaUU g j - m.betaVU g j) - (m.betaUV g j - m.betaVV g j)) *
              (Z₁ j 0 τ - Z₂ j 0 τ) +
              (m.betaUV g j - m.betaVV g j) * (Z₁ j τ τ - Z₂ j τ τ))
            ((m.betaVU g j - m.betaVV g j) * (Z₁ j 0 r₁ - Z₂ j 0 r₁))
          have ha3 := abs_add_le
            (((m.betaUU g j - m.betaVU g j) - (m.betaUV g j - m.betaVV g j)) *
              (Z₁ j 0 τ - Z₂ j 0 τ))
            ((m.betaUV g j - m.betaVV g j) * (Z₁ j τ τ - Z₂ j τ τ))
          simp only [abs_mul, abs_of_nonneg hd, abs_of_nonneg huv_vv, abs_of_nonneg hvu_vv,
            abs_of_nonneg hvv] at ha1 ha2 ha3
          linarith
        nlinarith [mul_nonneg hD (Real.exp_pos (α * r₁)).le]
      · have hd : 0 ≤ (m.betaUV g j - m.betaVV g j) - (m.betaUU g j - m.betaVU g j) :=
          sub_nonneg.mpr (le_of_not_ge h)
        have hre :
            (((m.betaUV g j - m.betaVV g j) - (m.betaUU g j - m.betaVU g j)) * Z₁ j τ r₁ +
              (m.betaUU g j - m.betaVU g j) * Z₁ j τ τ +
              (m.betaUU g j - m.betaUV g j) * Z₁ j 0 r₁ + m.betaVV g j * Z₁ j r₁ r₁) -
            (((m.betaUV g j - m.betaVV g j) - (m.betaUU g j - m.betaVU g j)) * Z₂ j τ r₁ +
              (m.betaUU g j - m.betaVU g j) * Z₂ j τ τ +
              (m.betaUU g j - m.betaUV g j) * Z₂ j 0 r₁ + m.betaVV g j * Z₂ j r₁ r₁) =
            ((m.betaUV g j - m.betaVV g j) - (m.betaUU g j - m.betaVU g j)) *
              (Z₁ j τ r₁ - Z₂ j τ r₁) +
              (m.betaUU g j - m.betaVU g j) * (Z₁ j τ τ - Z₂ j τ τ) +
              (m.betaUU g j - m.betaUV g j) * (Z₁ j 0 r₁ - Z₂ j 0 r₁) +
              m.betaVV g j * (Z₁ j r₁ r₁ - Z₂ j r₁ r₁) := by ring
        rw [hre]
        have htri : |((m.betaUV g j - m.betaVV g j) - (m.betaUU g j - m.betaVU g j)) *
              (Z₁ j τ r₁ - Z₂ j τ r₁) + (m.betaUU g j - m.betaVU g j) * (Z₁ j τ τ - Z₂ j τ τ) +
              (m.betaUU g j - m.betaUV g j) * (Z₁ j 0 r₁ - Z₂ j 0 r₁) +
              m.betaVV g j * (Z₁ j r₁ r₁ - Z₂ j r₁ r₁)| ≤
            ((m.betaUV g j - m.betaVV g j) - (m.betaUU g j - m.betaVU g j)) *
              |Z₁ j τ r₁ - Z₂ j τ r₁| + (m.betaUU g j - m.betaVU g j) * |Z₁ j τ τ - Z₂ j τ τ| +
              (m.betaUU g j - m.betaUV g j) * |Z₁ j 0 r₁ - Z₂ j 0 r₁| +
              m.betaVV g j * |Z₁ j r₁ r₁ - Z₂ j r₁ r₁| := by
          have ha1 := abs_add_le
            (((m.betaUV g j - m.betaVV g j) - (m.betaUU g j - m.betaVU g j)) *
              (Z₁ j τ r₁ - Z₂ j τ r₁) +
              (m.betaUU g j - m.betaVU g j) * (Z₁ j τ τ - Z₂ j τ τ) +
              (m.betaUU g j - m.betaUV g j) * (Z₁ j 0 r₁ - Z₂ j 0 r₁))
            (m.betaVV g j * (Z₁ j r₁ r₁ - Z₂ j r₁ r₁))
          have ha2 := abs_add_le
            (((m.betaUV g j - m.betaVV g j) - (m.betaUU g j - m.betaVU g j)) *
              (Z₁ j τ r₁ - Z₂ j τ r₁) +
              (m.betaUU g j - m.betaVU g j) * (Z₁ j τ τ - Z₂ j τ τ))
            ((m.betaUU g j - m.betaUV g j) * (Z₁ j 0 r₁ - Z₂ j 0 r₁))
          have ha3 := abs_add_le
            (((m.betaUV g j - m.betaVV g j) - (m.betaUU g j - m.betaVU g j)) *
              (Z₁ j τ r₁ - Z₂ j τ r₁))
            ((m.betaUU g j - m.betaVU g j) * (Z₁ j τ τ - Z₂ j τ τ))
          simp only [abs_mul, abs_of_nonneg hd, abs_of_nonneg huu_vu, abs_of_nonneg huu_uv,
            abs_of_nonneg hvv] at ha1 ha2 ha3
          linarith
        nlinarith [mul_nonneg hD (Real.exp_pos (α * r₁)).le]
    rw [← Finset.sum_mul] at hsum_j
    have hle_B : ∑ j : ι, (4 * m.betaUU g j) ≤ Bmax :=
      Finset.single_le_sum (f := fun g' => ∑ j : ι, (4 * m.betaUU g' j))
        (fun g' _ => Finset.sum_nonneg fun j _ => by
          have hp := hm.protection g' j
          linarith [(hp.1.trans hp.2.1).trans hp.2.2.2.1]) (Finset.mem_univ g)
    exact hsum_j.trans (by
      rw [mul_assoc Bmax D]
      exact mul_le_mul_of_nonneg_right hle_B (mul_nonneg hD (Real.exp_pos _).le))
  -- Bound `|cOp Z₁ g r₁ r₂ - cOp Z₂ g r₁ r₂| ≤ Bmax * D * exp(α * r₂)`
  have hcOp_diff : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ T →
      |cOp m Q.rate Z₁ g r₁ r₂ - cOp m Q.rate Z₂ g r₁ r₂| ≤ Bmax * D * Real.exp (α * r₂) := by
    intro r₁ r₂ hr₁ hr₁₂ hr₂T
    by_cases hN0 : m.size g = 0
    · have hm0 : m.initialS g = 0 := by
        linarith [(hm.initial g).1, (hm.initial g).2.1, (hm.initial g).2.2]
      have h0 : cOp m Q.rate Z₁ g r₁ r₂ = 0 ∧ cOp m Q.rate Z₂ g r₁ r₂ = 0 := by
        simp [cOp, hN0, hm0]
      rw [h0.1, h0.2, sub_self, abs_zero]
      positivity
    · have hNpos : 0 < m.size g := lt_of_le_of_ne (model_size_nonneg hm g) (Ne.symm hN0)
      have hratio_le : m.initialS g / m.size g ≤ 1 := by
        rw [div_le_one hNpos]; linarith [(hm.initial g).2.1, (hm.initial g).2.2]
      have hratio_nn : 0 ≤ m.initialS g / m.size g := div_nonneg (hm.initial g).1 hNpos.le
      have hrem_nn : 0 ≤ m.size g - doses (Q.rate g) r₂ :=
        sub_nonneg.mpr (hQ.groupCap g r₂ (hr₁.trans hr₁₂))
      have h1 : |(m.size g - doses (Q.rate g) r₂) *
          (Real.exp (-lamUOfZ m Z₁ g r₂) - Real.exp (-lamUOfZ m Z₂ g r₂))| ≤
          (m.size g - doses (Q.rate g) r₂) * (Bmax * D * Real.exp (α * r₂)) := by
        rw [abs_mul, abs_of_nonneg hrem_nn]
        exact mul_le_mul_of_nonneg_left
          ((abs_exp_neg_sub_le (lamUOfZ_nonneg hm hnn₁ g (hr₁.trans hr₁₂) hr₂T)
            (lamUOfZ_nonneg hm hnn₂ g (hr₁.trans hr₁₂) hr₂T)).trans
            (hlam_diff r₂ (hr₁.trans hr₁₂) hr₂T)) hrem_nn
      have hlam_cont : ∀ Z, IsContTri T Z →
          ContinuousOn (fun τ => Real.exp (-lamUOfZ m Z g τ)) (uIcc r₁ r₂) := fun Z hZ => by
        rw [uIcc_of_le hr₁₂]
        refine (Real.continuous_exp.comp continuous_neg).comp_continuousOn ?_
        unfold lamUOfZ
        refine continuousOn_finsetSum _ fun j _ => ?_
        exact (continuousOn_const.mul ((hZ j).comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun τ (hτ : τ ∈ Icc r₁ r₂) => ⟨le_rfl, hr₁.trans hτ.1, hτ.2.trans hr₂T⟩))).add
          (continuousOn_const.mul ((hZ j).comp (continuous_id.prodMk continuous_id).continuousOn
            (fun τ (hτ : τ ∈ Icc r₁ r₂) => ⟨hr₁.trans hτ.1, le_rfl, hτ.2.trans hr₂T⟩)))
      have h2 : |(∫ τ in r₁..r₂, Q.rate g τ * Real.exp (-lamUOfZ m Z₁ g τ)) -
          (∫ τ in r₁..r₂, Q.rate g τ * Real.exp (-lamUOfZ m Z₂ g τ))| ≤
          (∫ τ in r₁..r₂, Q.rate g τ) * (Bmax * D * Real.exp (α * r₂)) := by
        rw [← intervalIntegral.integral_sub
          ((hQ.integrable g).intervalIntegrable.mul_continuousOn (hlam_cont Z₁ hZ₁))
          ((hQ.integrable g).intervalIntegrable.mul_continuousOn (hlam_cont Z₂ hZ₂))]
        refine (intervalIntegral.abs_integral_le_integral_abs hr₁₂).trans ?_
        have hint_abs : IntervalIntegrable
            (fun τ => |Q.rate g τ * Real.exp (-lamUOfZ m Z₁ g τ) -
              Q.rate g τ * Real.exp (-lamUOfZ m Z₂ g τ)|) volume r₁ r₂ :=
          (((hQ.integrable g).intervalIntegrable.mul_continuousOn (hlam_cont Z₁ hZ₁)).sub
            ((hQ.integrable g).intervalIntegrable.mul_continuousOn (hlam_cont Z₂ hZ₂))).abs
        have hmono := intervalIntegral.integral_mono_on hr₁₂ hint_abs
          ((hQ.integrable g).intervalIntegrable.mul_const (Bmax * D * Real.exp (α * r₂)))
          fun τ hτ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg (hQ.nonneg g τ (hr₁.trans hτ.1))]
            refine mul_le_mul_of_nonneg_left ?_ (hQ.nonneg g τ (hr₁.trans hτ.1))
            exact ((abs_exp_neg_sub_le (lamUOfZ_nonneg hm hnn₁ g (hr₁.trans hτ.1) (hτ.2.trans hr₂T))
              (lamUOfZ_nonneg hm hnn₂ g (hr₁.trans hτ.1) (hτ.2.trans hr₂T))).trans
              (hlam_diff τ (hr₁.trans hτ.1) (hτ.2.trans hr₂T))).trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left hτ.2 hα_pos.le)) (mul_nonneg hBmax_nn hD))
        rw [intervalIntegral.integral_mul_const] at hmono
        exact hmono
      have hexp_cont : ∀ Z, IsContTri T Z →
          ContinuousOn (fun τ => Real.exp (-expArgOfZ m Z g τ r₁)) (uIcc 0 r₁) := fun Z hZ => by
        rw [uIcc_of_le hr₁]
        refine (Real.continuous_exp.comp continuous_neg).comp_continuousOn ?_
        unfold expArgOfZ
        refine continuousOn_finsetSum _ fun j _ => ?_
        split_ifs
        · refine (((continuousOn_const.mul ((hZ j).comp
              (continuous_const.prodMk continuous_id).continuousOn
              (fun τ (hτ : τ ∈ Icc 0 r₁) => ⟨le_rfl, hτ.1, (hτ.2.trans hr₁₂).trans hr₂T⟩))).add
            (continuousOn_const.mul ((hZ j).comp (continuous_id.prodMk continuous_id).continuousOn
              (fun τ (hτ : τ ∈ Icc 0 r₁) => ⟨hτ.1, le_rfl, (hτ.2.trans hr₁₂).trans hr₂T⟩)))).add
            continuousOn_const).add continuousOn_const
        · refine (((continuousOn_const.mul ((hZ j).comp
              (continuous_id.prodMk continuous_const).continuousOn
              (fun τ (hτ : τ ∈ Icc 0 r₁) => ⟨hτ.1, hτ.2, hr₁₂.trans hr₂T⟩))).add
            (continuousOn_const.mul ((hZ j).comp (continuous_id.prodMk continuous_id).continuousOn
              (fun τ (hτ : τ ∈ Icc 0 r₁) => ⟨hτ.1, le_rfl, (hτ.2.trans hr₁₂).trans hr₂T⟩)))).add
            continuousOn_const).add continuousOn_const
      have h3 : |(∫ τ in (0 : ℝ)..r₁, Q.rate g τ * Real.exp (-expArgOfZ m Z₁ g τ r₁)) -
          (∫ τ in (0 : ℝ)..r₁, Q.rate g τ * Real.exp (-expArgOfZ m Z₂ g τ r₁))| ≤
          (∫ τ in (0 : ℝ)..r₁, Q.rate g τ) * (Bmax * D * Real.exp (α * r₂)) := by
        rw [← intervalIntegral.integral_sub
          ((hQ.integrable g).intervalIntegrable.mul_continuousOn (hexp_cont Z₁ hZ₁))
          ((hQ.integrable g).intervalIntegrable.mul_continuousOn (hexp_cont Z₂ hZ₂))]
        refine (intervalIntegral.abs_integral_le_integral_abs hr₁).trans ?_
        have hint_abs : IntervalIntegrable
            (fun τ => |Q.rate g τ * Real.exp (-expArgOfZ m Z₁ g τ r₁) -
              Q.rate g τ * Real.exp (-expArgOfZ m Z₂ g τ r₁)|) volume 0 r₁ :=
          (((hQ.integrable g).intervalIntegrable.mul_continuousOn (hexp_cont Z₁ hZ₁)).sub
            ((hQ.integrable g).intervalIntegrable.mul_continuousOn (hexp_cont Z₂ hZ₂))).abs
        have hmono := intervalIntegral.integral_mono_on hr₁ hint_abs
          ((hQ.integrable g).intervalIntegrable.mul_const (Bmax * D * Real.exp (α * r₂)))
          fun τ hτ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg (hQ.nonneg g τ hτ.1)]
            refine mul_le_mul_of_nonneg_left ?_ (hQ.nonneg g τ hτ.1)
            exact ((abs_exp_neg_sub_le (expArgOfZ_nonneg hm hnn₁ g hτ.1 hτ.2 (hr₁₂.trans hr₂T))
              (expArgOfZ_nonneg hm hnn₂ g hτ.1 hτ.2 (hr₁₂.trans hr₂T))).trans
              (hexp_diff τ r₁ hτ.1 hτ.2 (hr₁₂.trans hr₂T))).trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left hr₁₂ hα_pos.le)) (mul_nonneg hBmax_nn hD))
        rw [intervalIntegral.integral_mul_const] at hmono
        exact hmono
      have hsplit : (∫ τ in r₁..r₂, Q.rate g τ) + (∫ τ in (0 : ℝ)..r₁, Q.rate g τ) =
          doses (Q.rate g) r₂ := by
        rw [add_comm]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hQ.integrable g).intervalIntegrable (hQ.integrable g).intervalIntegrable
      unfold cOp
      have hre : (m.initialS g - m.initialS g / m.size g *
            ((m.size g - doses (Q.rate g) r₂) * Real.exp (-lamUOfZ m Z₁ g r₂) +
              (∫ τ in r₁..r₂, Q.rate g τ * Real.exp (-lamUOfZ m Z₁ g τ)) +
              (∫ τ in (0 : ℝ)..r₁, Q.rate g τ * Real.exp (-expArgOfZ m Z₁ g τ r₁)))) -
          (m.initialS g - m.initialS g / m.size g *
            ((m.size g - doses (Q.rate g) r₂) * Real.exp (-lamUOfZ m Z₂ g r₂) +
              (∫ τ in r₁..r₂, Q.rate g τ * Real.exp (-lamUOfZ m Z₂ g τ)) +
              (∫ τ in (0 : ℝ)..r₁, Q.rate g τ * Real.exp (-expArgOfZ m Z₂ g τ r₁)))) =
          -(m.initialS g / m.size g) *
            ((m.size g - doses (Q.rate g) r₂) *
              (Real.exp (-lamUOfZ m Z₁ g r₂) - Real.exp (-lamUOfZ m Z₂ g r₂)) +
            ((∫ τ in r₁..r₂, Q.rate g τ * Real.exp (-lamUOfZ m Z₁ g τ)) -
              (∫ τ in r₁..r₂, Q.rate g τ * Real.exp (-lamUOfZ m Z₂ g τ))) +
            ((∫ τ in (0 : ℝ)..r₁, Q.rate g τ * Real.exp (-expArgOfZ m Z₁ g τ r₁)) -
              (∫ τ in (0 : ℝ)..r₁, Q.rate g τ * Real.exp (-expArgOfZ m Z₂ g τ r₁)))) := by ring
      rw [hre, abs_mul, abs_neg, abs_of_nonneg hratio_nn]
      have htri : |((m.size g - doses (Q.rate g) r₂) *
            (Real.exp (-lamUOfZ m Z₁ g r₂) - Real.exp (-lamUOfZ m Z₂ g r₂)) +
          ((∫ τ in r₁..r₂, Q.rate g τ * Real.exp (-lamUOfZ m Z₁ g τ)) -
            (∫ τ in r₁..r₂, Q.rate g τ * Real.exp (-lamUOfZ m Z₂ g τ))) +
          ((∫ τ in (0 : ℝ)..r₁, Q.rate g τ * Real.exp (-expArgOfZ m Z₁ g τ r₁)) -
            (∫ τ in (0 : ℝ)..r₁, Q.rate g τ * Real.exp (-expArgOfZ m Z₂ g τ r₁))))| ≤
          m.size g * (Bmax * D * Real.exp (α * r₂)) := by
        have ha1 := abs_add_le
          ((m.size g - doses (Q.rate g) r₂) *
            (Real.exp (-lamUOfZ m Z₁ g r₂) - Real.exp (-lamUOfZ m Z₂ g r₂)) +
          ((∫ τ in r₁..r₂, Q.rate g τ * Real.exp (-lamUOfZ m Z₁ g τ)) -
            (∫ τ in r₁..r₂, Q.rate g τ * Real.exp (-lamUOfZ m Z₂ g τ))))
          ((∫ τ in (0 : ℝ)..r₁, Q.rate g τ * Real.exp (-expArgOfZ m Z₁ g τ r₁)) -
            (∫ τ in (0 : ℝ)..r₁, Q.rate g τ * Real.exp (-expArgOfZ m Z₂ g τ r₁)))
        have ha2 := abs_add_le
          ((m.size g - doses (Q.rate g) r₂) *
            (Real.exp (-lamUOfZ m Z₁ g r₂) - Real.exp (-lamUOfZ m Z₂ g r₂)))
          ((∫ τ in r₁..r₂, Q.rate g τ * Real.exp (-lamUOfZ m Z₁ g τ)) -
            (∫ τ in r₁..r₂, Q.rate g τ * Real.exp (-lamUOfZ m Z₂ g τ)))
        have hsum_eq : (m.size g - doses (Q.rate g) r₂) * (Bmax * D * Real.exp (α * r₂)) +
            (∫ τ in r₁..r₂, Q.rate g τ) * (Bmax * D * Real.exp (α * r₂)) +
            (∫ τ in (0 : ℝ)..r₁, Q.rate g τ) * (Bmax * D * Real.exp (α * r₂)) =
            m.size g * (Bmax * D * Real.exp (α * r₂)) := by
          rw [← add_mul, ← add_mul, add_assoc, hsplit, sub_add_cancel]
        linarith
      calc
        m.initialS g / m.size g * |_|
            ≤ m.initialS g / m.size g * (m.size g * (Bmax * D * Real.exp (α * r₂))) :=
            mul_le_mul_of_nonneg_left htri hratio_nn
        _ = m.initialS g * (Bmax * D * Real.exp (α * r₂)) := by field_simp [hNpos.ne']
        _ ≤ 1 * (Bmax * D * Real.exp (α * r₂)) := by
            have hS_le : m.initialS g ≤ 1 := by
              linarith [(hm.initial g).2.1, (hm.initial g).2.2, model_size_le_one hm g]
            exact mul_le_mul_of_nonneg_right hS_le (by positivity)
        _ = Bmax * D * Real.exp (α * r₂) := one_mul _
  -- Integrate the `cOp` bound over `v` in `psiOp`
  have hc1 := cOp_continuousOn hQ hT hZ₁ g
  have hc2 := cOp_continuousOn hQ hT hZ₂ g
  have hmuU : 0 < m.muU g := (hm.removal g).1
  have hmuV : 0 < m.muV g := lt_of_lt_of_le hmuU (hm.removal g).2
  have hexp_int : ∀ a b : ℝ, a ≤ b →
      ∫ v in a..b, Bmax * D * Real.exp (α * (t - v)) =
        Bmax * D / α * (Real.exp (α * (t - a)) - Real.exp (α * (t - b))) := by
    intro a b _
    have hderiv : ∀ v ∈ uIcc a b,
        HasDerivAt (fun x => -(Bmax * D / α) * Real.exp (α * (t - x)))
          (Bmax * D * Real.exp (α * (t - v))) v := fun v _ => by
      have h1 : HasDerivAt (fun x => α * (t - x)) (-α) v := by
        have := ((hasDerivAt_id' v).const_sub t).const_mul α
        convert this using 1; ring
      have h2 := h1.exp.const_mul (-(Bmax * D / α))
      convert h2 using 1
      field_simp [hα_pos.ne']
    have hint_e : IntervalIntegrable (fun v => Bmax * D * Real.exp (α * (t - v))) volume a b :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_sub_id t)))).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_e]
    ring
  have hb2 : |(∫ v in s..t, Real.exp (-m.muU g * v) * cOp m Q.rate Z₁ g 0 (t - v)) -
      (∫ v in s..t, Real.exp (-m.muU g * v) * cOp m Q.rate Z₂ g 0 (t - v))| ≤
      ∫ v in s..t, Bmax * D * Real.exp (α * (t - v)) := by
    have hi1 : IntervalIntegrable
        (fun v => Real.exp (-m.muU g * v) * cOp m Q.rate Z₁ g 0 (t - v)) volume s t :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hc1.comp (continuous_const.prodMk (continuous_sub_id t)).continuousOn
          (fun v hv => by
            rw [uIcc_of_le hst] at hv
            exact ⟨le_rfl, by linarith [hv.2], by linarith [hv.1, hs, htT]⟩))).intervalIntegrable
    have hi2 : IntervalIntegrable
        (fun v => Real.exp (-m.muU g * v) * cOp m Q.rate Z₂ g 0 (t - v)) volume s t :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hc2.comp (continuous_const.prodMk (continuous_sub_id t)).continuousOn
          (fun v hv => by
            rw [uIcc_of_le hst] at hv
            exact ⟨le_rfl, by linarith [hv.2], by linarith [hv.1, hs, htT]⟩))).intervalIntegrable
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine (intervalIntegral.abs_integral_le_integral_abs hst).trans ?_
    refine intervalIntegral.integral_mono_on hst (hi1.sub hi2).abs
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_sub_id t)))).intervalIntegrable s t)
      fun v hv => ?_
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have he1 : Real.exp (-m.muU g * v) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hs, hv.1, hmuU]
    exact (mul_le_mul_of_nonneg_right he1 (abs_nonneg _)).trans (by
      rw [one_mul]
      exact hcOp_diff 0 (t - v) le_rfl (by linarith [hv.2]) (by linarith [hs, hv.1, htT]))
  have hb3 : |(∫ v in (0 : ℝ)..s,
      (Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v)) * cOp m Q.rate Z₁ g 0 (t - v)) -
      (∫ v in (0 : ℝ)..s,
      (Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v)) * cOp m Q.rate Z₂ g 0 (t - v))| ≤
      ∫ v in (0 : ℝ)..s, Bmax * D * Real.exp (α * (t - v)) := by
    have hi1 : IntervalIntegrable
        (fun v => (Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v)) *
          cOp m Q.rate Z₁ g 0 (t - v)) volume 0 s :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.mul
        (hc1.comp (continuous_const.prodMk (continuous_sub_id t)).continuousOn
          (fun v hv => by rw [uIcc_of_le hs] at hv; exact ⟨le_rfl, by linarith [hv.2, hst],
            by linarith [hv.1, htT]⟩))).intervalIntegrable
    have hi2 : IntervalIntegrable
        (fun v => (Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v)) *
          cOp m Q.rate Z₂ g 0 (t - v)) volume 0 s :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.mul
        (hc2.comp (continuous_const.prodMk (continuous_sub_id t)).continuousOn
          (fun v hv => by rw [uIcc_of_le hs] at hv; exact ⟨le_rfl, by linarith [hv.2, hst],
            by linarith [hv.1, htT]⟩))).intervalIntegrable
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine (intervalIntegral.abs_integral_le_integral_abs hs).trans ?_
    refine intervalIntegral.integral_mono_on hs (hi1.sub hi2).abs
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_sub_id t)))).intervalIntegrable 0 s)
      fun v hv => ?_
    have hdiff_nn : 0 ≤ Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hv.1, (hm.removal g).2]))
    have hdiff_le : Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v) ≤ 1 := by
      have : Real.exp (-m.muU g * v) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith [hv.1, hmuU]
      linarith [Real.exp_pos (-m.muV g * v)]
    rw [← mul_sub, abs_mul, abs_of_nonneg hdiff_nn]
    exact (mul_le_mul_of_nonneg_right hdiff_le (abs_nonneg _)).trans (by
      rw [one_mul]
      exact hcOp_diff 0 (t - v) le_rfl (by linarith [hv.2, hst]) (by linarith [hv.1, htT]))
  have hb4 : |(∫ v in (0 : ℝ)..s, Real.exp (-m.muV g * v) * cOp m Q.rate Z₁ g (s - v) (t - v)) -
      (∫ v in (0 : ℝ)..s, Real.exp (-m.muV g * v) * cOp m Q.rate Z₂ g (s - v) (t - v))| ≤
      ∫ v in (0 : ℝ)..s, Bmax * D * Real.exp (α * (t - v)) := by
    have hi1 : IntervalIntegrable
        (fun v => Real.exp (-m.muV g * v) * cOp m Q.rate Z₁ g (s - v) (t - v)) volume 0 s :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hc1.comp ((continuous_sub_id s).prodMk (continuous_sub_id t)).continuousOn
          (fun v hv => by rw [uIcc_of_le hs] at hv; exact ⟨by linarith [hv.2], by linarith [hst],
            by linarith [hv.1, htT]⟩))).intervalIntegrable
    have hi2 : IntervalIntegrable
        (fun v => Real.exp (-m.muV g * v) * cOp m Q.rate Z₂ g (s - v) (t - v)) volume 0 s :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hc2.comp ((continuous_sub_id s).prodMk (continuous_sub_id t)).continuousOn
          (fun v hv => by rw [uIcc_of_le hs] at hv; exact ⟨by linarith [hv.2], by linarith [hst],
            by linarith [hv.1, htT]⟩))).intervalIntegrable
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine (intervalIntegral.abs_integral_le_integral_abs hs).trans ?_
    refine intervalIntegral.integral_mono_on hs (hi1.sub hi2).abs
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_sub_id t)))).intervalIntegrable 0 s)
      fun v hv => ?_
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have he1 : Real.exp (-m.muV g * v) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hv.1, hmuV]
    exact (mul_le_mul_of_nonneg_right he1 (abs_nonneg _)).trans (by
      rw [one_mul]
      exact hcOp_diff (s - v) (t - v) (by linarith [hv.2]) (by linarith [hst])
        (by linarith [hv.1, htT]))
  unfold psiOp
  have hre :
      ((∫ v in (0 : ℝ)..t, Real.exp (-m.muU g * v) * m.initialI g) +
        (∫ v in s..t, Real.exp (-m.muU g * v) * cOp m Q.rate Z₁ g 0 (t - v)) +
        (∫ v in (0 : ℝ)..s,
          (Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v)) * cOp m Q.rate Z₁ g 0 (t - v)) +
        (∫ v in (0 : ℝ)..s, Real.exp (-m.muV g * v) * cOp m Q.rate Z₁ g (s - v) (t - v))) -
      ((∫ v in (0 : ℝ)..t, Real.exp (-m.muU g * v) * m.initialI g) +
        (∫ v in s..t, Real.exp (-m.muU g * v) * cOp m Q.rate Z₂ g 0 (t - v)) +
        (∫ v in (0 : ℝ)..s,
          (Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v)) * cOp m Q.rate Z₂ g 0 (t - v)) +
        (∫ v in (0 : ℝ)..s, Real.exp (-m.muV g * v) * cOp m Q.rate Z₂ g (s - v) (t - v))) =
      ((∫ v in s..t, Real.exp (-m.muU g * v) * cOp m Q.rate Z₁ g 0 (t - v)) -
        (∫ v in s..t, Real.exp (-m.muU g * v) * cOp m Q.rate Z₂ g 0 (t - v))) +
      ((∫ v in (0 : ℝ)..s,
          (Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v)) * cOp m Q.rate Z₁ g 0 (t - v)) -
        (∫ v in (0 : ℝ)..s,
          (Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v)) * cOp m Q.rate Z₂ g 0 (t - v))) +
      ((∫ v in (0 : ℝ)..s, Real.exp (-m.muV g * v) * cOp m Q.rate Z₁ g (s - v) (t - v)) -
        (∫ v in (0 : ℝ)..s, Real.exp (-m.muV g * v) * cOp m Q.rate Z₂ g (s - v) (t - v))) := by
    ring
  rw [hre]
  have hsum_int : (∫ v in s..t, Bmax * D * Real.exp (α * (t - v))) +
      (∫ v in (0 : ℝ)..s, Bmax * D * Real.exp (α * (t - v))) +
      (∫ v in (0 : ℝ)..s, Bmax * D * Real.exp (α * (t - v))) ≤
      2 * (Bmax * D / α * Real.exp (α * t)) := by
    rw [hexp_int s t hst, hexp_int 0 s hs]
    have h1 : Real.exp (α * (t - s)) ≤ Real.exp (α * t) :=
      Real.exp_le_exp.mpr (by nlinarith [hs, hα_pos])
    have h2 : 0 ≤ Real.exp (α * (t - t)) := (Real.exp_pos _).le
    have h3 : 0 ≤ Real.exp (α * (t - s)) := (Real.exp_pos _).le
    have h4 : 0 ≤ Bmax * D / α := by positivity
    simp only [sub_zero]
    nlinarith
  have hhalf : 2 * (Bmax * D / α * Real.exp (α * t)) ≤ (1 / 2 : ℝ) * D * Real.exp (α * t) := by
    have h1 : 2 * Bmax / α ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hα_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp only [α, C₀]
      linarith
    have heq : 2 * (Bmax * D / α * Real.exp (α * t)) =
        (2 * Bmax / α) * (D * Real.exp (α * t)) := by ring
    rw [heq, mul_assoc (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_right h1 (mul_nonneg hD (Real.exp_pos _).le)
  have htri :
      |((∫ v in s..t, Real.exp (-m.muU g * v) * cOp m Q.rate Z₁ g 0 (t - v)) -
          (∫ v in s..t, Real.exp (-m.muU g * v) * cOp m Q.rate Z₂ g 0 (t - v))) +
        ((∫ v in (0 : ℝ)..s,
            (Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v)) * cOp m Q.rate Z₁ g 0 (t - v)) -
          (∫ v in (0 : ℝ)..s,
            (Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v)) *
              cOp m Q.rate Z₂ g 0 (t - v))) +
        ((∫ v in (0 : ℝ)..s, Real.exp (-m.muV g * v) * cOp m Q.rate Z₁ g (s - v) (t - v)) -
          (∫ v in (0 : ℝ)..s,
            Real.exp (-m.muV g * v) * cOp m Q.rate Z₂ g (s - v) (t - v)))| ≤
      |(∫ v in s..t, Real.exp (-m.muU g * v) * cOp m Q.rate Z₁ g 0 (t - v)) -
          (∫ v in s..t, Real.exp (-m.muU g * v) * cOp m Q.rate Z₂ g 0 (t - v))| +
        |(∫ v in (0 : ℝ)..s,
            (Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v)) * cOp m Q.rate Z₁ g 0 (t - v)) -
          (∫ v in (0 : ℝ)..s,
            (Real.exp (-m.muU g * v) - Real.exp (-m.muV g * v)) *
              cOp m Q.rate Z₂ g 0 (t - v))| +
        |(∫ v in (0 : ℝ)..s, Real.exp (-m.muV g * v) * cOp m Q.rate Z₁ g (s - v) (t - v)) -
          (∫ v in (0 : ℝ)..s,
            Real.exp (-m.muV g * v) * cOp m Q.rate Z₂ g (s - v) (t - v))| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith [htri, hb2, hb3, hb4, hsum_int, hhalf]

/-- Core comparison: if `Q` dominates `P`, then `solZ m Q ≤ solZ m P` on `[0, T]`. -/
private lemma solZ_le_of_dominates {m : Model ι} (hm : m.Valid) {P Q : Program ι}
    (hP : Admissible m P) (hQ : Admissible m Q) (hdom : Dominates Q P)
    {T : ℝ} (hT : 0 ≤ T) (g : ι) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    solZ m Q g s t ≤ solZ m P g s t := by
  obtain ⟨α, hα, hcontr⟩ := psiOp_bielecki_contraction hm hQ hT
  let Zseq : ℕ → ι → ℝ → ℝ → ℝ := fun k => Nat.iterate (psiOp m Q.rate) k (solZ m P)
  have hZ_cont : ∀ k, IsContTri T (Zseq k) := by
    intro k
    induction k with
    | zero => exact solZ_isContTri hP hT
    | succ k ih =>
        simpa only [Zseq, Function.iterate_succ_apply'] using psiOp_isContTri hQ hT ih
  have hZ_nn : ∀ k j a b, 0 ≤ a → a ≤ b → b ≤ T → 0 ≤ Zseq k j a b := by
    intro k
    induction k with
    | zero =>
        intro j a b ha hab _
        unfold Zseq solZ
        simp only [Function.iterate_zero, id_eq]
        have hmuU := (hm.removal j).1
        have hmuV : 0 < m.muV j := lt_of_lt_of_le hmuU (hm.removal j).2
        exact add_nonneg (div_nonneg ((hP.solves j).1 b (ha.trans hab)).2.2.1 hmuU.le)
          (div_nonneg ((hP.solves j).1 a ha).2.2.2.2.2 hmuV.le)
    | succ k ih =>
        intro j a b ha hab hbT
        simpa only [Zseq, Function.iterate_succ_apply'] using
          psiOp_nonneg hm hQ hT (hZ_cont k) ih j ha hab hbT
  have hZ_le_P : ∀ k j a b, 0 ≤ a → a ≤ b → b ≤ T → Zseq k j a b ≤ solZ m P j a b := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _; exact le_rfl
    | succ k ih =>
        intro j a b ha hab hbT
        simp only [Zseq, Function.iterate_succ_apply']
        have h1 : psiOp m Q.rate (Zseq k) j a b ≤ psiOp m Q.rate (solZ m P) j a b :=
          psiOp_mono_Z hm hQ hT (hZ_cont k) (solZ_isContTri hP hT) ih j ha hab hbT
        have h2 : psiOp m Q.rate (solZ m P) j a b ≤ psiOp m P.rate (solZ m P) j a b := by
          unfold psiOp
          have hmu := (hm.removal j).2
          have hcQ := cOp_continuousOn hQ hT (solZ_isContTri hP hT) j
          have hcP := cOp_continuousOn hP hT (solZ_isContTri hP hT) j
          have ha2 : ∫ v in a..b, Real.exp (-m.muU j * v) * cOp m Q.rate (solZ m P) j 0 (b - v) ≤
              ∫ v in a..b, Real.exp (-m.muU j * v) * cOp m P.rate (solZ m P) j 0 (b - v) := by
            refine intervalIntegral.integral_mono_on hab ?_ ?_ fun v hv =>
              mul_le_mul_of_nonneg_left (cOp_dom_le hm hP hQ hdom j le_rfl (by linarith [hv.2]))
                (Real.exp_pos _).le
            · exact (((Real.continuous_exp.comp
                  (continuous_const.mul continuous_id)).continuousOn).mul
                (hcQ.comp (continuous_const.prodMk (continuous_sub_id b)).continuousOn
                  (fun v hv => by rw [uIcc_of_le hab] at hv; exact ⟨le_rfl, by linarith [hv.2],
                    by linarith [hv.1, ha, hbT]⟩))).intervalIntegrable
            · exact (((Real.continuous_exp.comp
                  (continuous_const.mul continuous_id)).continuousOn).mul
                (hcP.comp (continuous_const.prodMk (continuous_sub_id b)).continuousOn
                  (fun v hv => by rw [uIcc_of_le hab] at hv; exact ⟨le_rfl, by linarith [hv.2],
                    by linarith [hv.1, ha, hbT]⟩))).intervalIntegrable
          have ha3 : ∫ v in (0 : ℝ)..a,
              (Real.exp (-m.muU j * v) - Real.exp (-m.muV j * v)) *
                cOp m Q.rate (solZ m P) j 0 (b - v) ≤
              ∫ v in (0 : ℝ)..a,
              (Real.exp (-m.muU j * v) - Real.exp (-m.muV j * v)) *
                cOp m P.rate (solZ m P) j 0 (b - v) := by
            refine intervalIntegral.integral_mono_on ha ?_ ?_ fun v hv =>
              mul_le_mul_of_nonneg_left
                (cOp_dom_le hm hP hQ hdom j le_rfl (by linarith [hv.2, hab]))
                (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hv.1, hmu])))
            · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
                (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.mul
                (hcQ.comp (continuous_const.prodMk (continuous_sub_id b)).continuousOn
                  (fun v hv => by rw [uIcc_of_le ha] at hv; exact ⟨le_rfl, by linarith [hv.2, hab],
                    by linarith [hv.1, hbT]⟩))).intervalIntegrable
            · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
                (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.mul
                (hcP.comp (continuous_const.prodMk (continuous_sub_id b)).continuousOn
                  (fun v hv => by rw [uIcc_of_le ha] at hv; exact ⟨le_rfl, by linarith [hv.2, hab],
                    by linarith [hv.1, hbT]⟩))).intervalIntegrable
          have ha4 : ∫ v in (0 : ℝ)..a,
              Real.exp (-m.muV j * v) * cOp m Q.rate (solZ m P) j (a - v) (b - v) ≤
              ∫ v in (0 : ℝ)..a,
              Real.exp (-m.muV j * v) * cOp m P.rate (solZ m P) j (a - v) (b - v) := by
            refine intervalIntegral.integral_mono_on ha ?_ ?_ fun v hv =>
              mul_le_mul_of_nonneg_left
                (cOp_dom_le hm hP hQ hdom j (by linarith [hv.2]) (by linarith [hab]))
                (Real.exp_pos _).le
            · exact (((Real.continuous_exp.comp
                  (continuous_const.mul continuous_id)).continuousOn).mul
                (hcQ.comp ((continuous_sub_id a).prodMk (continuous_sub_id b)).continuousOn
                  (fun v hv => by rw [uIcc_of_le ha] at hv; exact ⟨by linarith [hv.2],
                    by linarith [hab], by linarith [hv.1, hbT]⟩))).intervalIntegrable
            · exact (((Real.continuous_exp.comp
                  (continuous_const.mul continuous_id)).continuousOn).mul
                (hcP.comp ((continuous_sub_id a).prodMk (continuous_sub_id b)).continuousOn
                  (fun v hv => by rw [uIcc_of_le ha] at hv; exact ⟨by linarith [hv.2],
                    by linarith [hab], by linarith [hv.1, hbT]⟩))).intervalIntegrable
          linarith
        rw [← solZ_eq_psiOp hm hP j ha hab] at h2
        exact h1.trans h2
  -- Bound initial distance `|solZ m P - solZ m Q| ≤ D₀ * exp(α * b)`
  let D₀ : ℝ := ∑ j : ι, (2 / m.muU j + 2 / m.muV j)
  have hD₀_nn : 0 ≤ D₀ := Finset.sum_nonneg fun j _ => by
    have hmuU := (hm.removal j).1
    have hmuV : 0 < m.muV j := lt_of_lt_of_le hmuU (hm.removal j).2
    positivity
  have hQ_nn : ∀ j a b, 0 ≤ a → a ≤ b → b ≤ T → 0 ≤ solZ m Q j a b := by
    intro j a b ha hab _
    unfold solZ
    have hmuU := (hm.removal j).1
    have hmuV : 0 < m.muV j := lt_of_lt_of_le hmuU (hm.removal j).2
    exact add_nonneg (div_nonneg ((hQ.solves j).1 b (ha.trans hab)).2.2.1 hmuU.le)
      (div_nonneg ((hQ.solves j).1 a ha).2.2.2.2.2 hmuV.le)
  have hdist_k : ∀ k j a b, 0 ≤ a → a ≤ b → b ≤ T →
      |Zseq k j a b - solZ m Q j a b| ≤ (1 / 2 : ℝ) ^ k * D₀ * Real.exp (α * b) := by
    intro k
    induction k with
    | zero =>
        intro j a b ha hab _
        simp only [Zseq, Function.iterate_zero, id_eq, pow_zero, one_mul]
        have hmuU := (hm.removal j).1
        have hmuV : 0 < m.muV j := lt_of_lt_of_le hmuU (hm.removal j).2
        have hsz := model_size_le_one hm j
        have h1 : |solZ m P j a b - solZ m Q j a b| ≤ 2 / m.muU j + 2 / m.muV j := by
          unfold solZ
          have hP_le := mass_le_size hm hP.solves j (ha.trans hab)
          have hPa_le := mass_le_size hm hP.solves j ha
          have hQ_le := mass_le_size hm hQ.solves j (ha.trans hab)
          have hQa_le := mass_le_size hm hQ.solves j ha
          have hP_nn := (hP.solves j).1 (b) (ha.trans hab)
          have hPa_nn := (hP.solves j).1 a ha
          have hQ_nn' := (hQ.solves j).1 b (ha.trans hab)
          have hQa_nn := (hQ.solves j).1 a ha
          have hU : |(P.path b j).r / m.muU j - (Q.path b j).r / m.muU j| ≤ 2 / m.muU j := by
            rw [← sub_div, abs_div, abs_of_pos hmuU]
            refine div_le_div_of_nonneg_right ?_ hmuU.le
            have := abs_sub (P.path b j).r (Q.path b j).r
            rw [abs_of_nonneg hP_nn.2.2.1, abs_of_nonneg hQ_nn'.2.2.1] at this
            linarith [hP_le.2.2.1, hQ_le.2.2.1]
          have hV : |(P.path a j).rv / m.muV j - (Q.path a j).rv / m.muV j| ≤ 2 / m.muV j := by
            rw [← sub_div, abs_div, abs_of_pos hmuV]
            refine div_le_div_of_nonneg_right ?_ hmuV.le
            have := abs_sub (P.path a j).rv (Q.path a j).rv
            rw [abs_of_nonneg hPa_nn.2.2.2.2.2, abs_of_nonneg hQa_nn.2.2.2.2.2] at this
            linarith [hPa_le.2.2.2.2.2, hQa_le.2.2.2.2.2]
          have hre : ((P.path b j).r / m.muU j + (P.path a j).rv / m.muV j) -
              ((Q.path b j).r / m.muU j + (Q.path a j).rv / m.muV j) =
              ((P.path b j).r / m.muU j - (Q.path b j).r / m.muU j) +
              ((P.path a j).rv / m.muV j - (Q.path a j).rv / m.muV j) := by ring
          rw [hre]
          exact (abs_add_le _ _).trans (add_le_add hU hV)
        have h2 : 2 / m.muU j + 2 / m.muV j ≤ D₀ :=
          Finset.single_le_sum (f := fun j' => 2 / m.muU j' + 2 / m.muV j')
            (fun j' _ => by
              have hmuU' := (hm.removal j').1
              have hmuV' : 0 < m.muV j' := lt_of_lt_of_le hmuU' (hm.removal j').2
              positivity) (Finset.mem_univ j)
        have hexp1 : 1 ≤ Real.exp (α * b) := by
          rw [Real.one_le_exp_iff]; exact mul_nonneg hα.le (ha.trans hab)
        calc
          |solZ m P j a b - solZ m Q j a b| ≤ D₀ := h1.trans h2
          _ = D₀ * 1 := (mul_one D₀).symm
          _ ≤ D₀ * Real.exp (α * b) := mul_le_mul_of_nonneg_left hexp1 hD₀_nn
    | succ k ih =>
        intro j a b ha hab hbT
        simp only [Zseq, Function.iterate_succ_apply']
        rw [solZ_eq_psiOp hm hQ j ha hab]
        have hstep := hcontr (hZ_cont k) (solZ_isContTri hQ hT) (hZ_nn k) hQ_nn
          (by positivity : 0 ≤ (1 / 2 : ℝ) ^ k * D₀) ih j a b ha hab hbT
        convert hstep using 1
        ring
  -- Take `k → ∞`: `solZ m Q g s t ≤ solZ m P g s t`
  by_contra hlt
  have hpos : 0 < solZ m Q g s t - solZ m P g s t := sub_pos.mpr (not_le.mp hlt)
  have htend : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * D₀ * Real.exp (α * t)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (hpow.mul (tendsto_const_nhds (x := D₀))).mul
      (tendsto_const_nhds (x := Real.exp (α * t)))
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
  have h1 := hZ_le_P k g s t hs hst htT
  have h2 := hdist_k k g s t hs hst htT
  have h3 := (abs_le.mp h2).1
  linarith

/-- Theorem 1. Let `P` and `Q` be admissible for the same valid model. If
`∫₀ᵗ P.rate g ≤ ∫₀ᵗ Q.rate g` for every group `g` and time `t ≥ 0`, then the terminal
burdens satisfy `burden w Q ≤ burden w P` for nonnegative group weights and severity multipliers
in `[0,1]`. No common aggregate capacity or supply bound is needed. -/
theorem burden_le_of_dominates (m : Model ι) (hm : m.Valid) (w : Weights ι)
    (P Q : Program ι) (hP : Admissible m P) (hQ : Admissible m Q) (h : Dominates Q P) :
    burden w Q ≤ burden w P := by
  refine burden_le_of_terminal_comparison w ?_ ?_
  · intro g
    refine le_of_tendsto_of_tendsto (hQ.limitU g) (hP.limitU g) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hZ := solZ_le_of_dominates hm hP hQ h ht g le_rfl ht le_rfl
    unfold solZ at hZ
    have hrvP : (P.path 0 g).rv = 0 := by simpa using ((hP.solves g).2.2.2.2.2.2 0 le_rfl).2
    have hrvQ : (Q.path 0 g).rv = 0 := by simpa using ((hQ.solves g).2.2.2.2.2.2 0 le_rfl).2
    rw [hrvP, hrvQ, zero_div, add_zero, add_zero] at hZ
    exact (div_le_div_iff_of_pos_right (hm.removal g).1).mp hZ
  · intro g
    have hlimQ : Tendsto (fun t => ((Q.path t g).i + (Q.path t g).r - m.initialI g) +
        ((Q.path t g).iv + (Q.path t g).rv)) atTop
        (𝓝 ((0 + Q.removed g - m.initialI g) + (0 + Q.removedV g))) :=
      (((infected_tendsto_zero hm hQ g).1.add (hQ.limitU g)).sub tendsto_const_nhds).add
        ((infected_tendsto_zero hm hQ g).2.add (hQ.limitV g))
    have hlimP : Tendsto (fun t => ((P.path t g).i + (P.path t g).r - m.initialI g) +
        ((P.path t g).iv + (P.path t g).rv)) atTop
        (𝓝 ((0 + P.removed g - m.initialI g) + (0 + P.removedV g))) :=
      (((infected_tendsto_zero hm hP g).1.add (hP.limitU g)).sub tendsto_const_nhds).add
        ((infected_tendsto_zero hm hP g).2.add (hP.limitV g))
    have hle := le_of_tendsto_of_tendsto hlimQ hlimP (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [← cOp_solZ_eq hm hQ g ht le_rfl, ← cOp_solZ_eq hm hP g ht le_rfl]
      have h1 : cOp m Q.rate (solZ m Q) g t t ≤ cOp m Q.rate (solZ m P) g t t :=
        cOp_mono_Z hm hQ (solZ_isContTri hQ ht) (solZ_isContTri hP ht)
          (fun j a b ha hab hbT => solZ_le_of_dominates hm hP hQ h ht j ha hab hbT)
          g ht le_rfl le_rfl
      have h2 : cOp m Q.rate (solZ m P) g t t ≤ cOp m P.rate (solZ m P) g t t :=
        cOp_dom_le hm hP hQ h g ht le_rfl
      exact h1.trans h2)
    linarith

end Theorem1

/-! ### Section 3: Existence of global solutions for `RateAdmissible` rates -/

section Existence

private noncomputable def clampUnit (r : ℝ) : ℝ := max 0 (min 1 r)

private lemma clampUnit_nonneg (r : ℝ) : 0 ≤ clampUnit r := le_max_left _ _

private lemma clampUnit_le_one (r : ℝ) : clampUnit r ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma clampUnit_eq_self {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : clampUnit r = r := by
  simp [clampUnit, min_eq_right h1, h0]

private lemma clampUnit_eq_zero_of_neg {r : ℝ} (hr : r < 0) : clampUnit r = 0 := by
  rw [clampUnit, max_eq_left]
  exact (min_le_right _ _).trans hr.le

private lemma clampUnit_eq_one_of_one_lt {r : ℝ} (hr : 1 < r) : clampUnit r = 1 := by
  rw [clampUnit, min_eq_left hr.le, max_eq_right zero_le_one]

private lemma abs_clampUnit_sub_le (a b : ℝ) : |clampUnit a - clampUnit b| ≤ |a - b| := by
  rw [clampUnit, clampUnit]
  have hmax : ∀ c x y : ℝ, |max c x - max c y| ≤ |x - y| := fun c x y => by
    by_cases hcx : c ≤ x <;> by_cases hcy : c ≤ y
    · simp [max_eq_right hcx, max_eq_right hcy]
    · rw [max_eq_right hcx, max_eq_left (le_of_not_ge hcy), abs_le]
      constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]
    · rw [max_eq_left (le_of_not_ge hcx), max_eq_right hcy, abs_le]
      constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]
    · simp [max_eq_left (le_of_not_ge hcx), max_eq_left (le_of_not_ge hcy)]
  have hmin : ∀ c x y : ℝ, |min c x - min c y| ≤ |x - y| := fun c x y => by
    by_cases hcx : c ≤ x <;> by_cases hcy : c ≤ y
    · simp [min_eq_left hcx, min_eq_left hcy]
    · rw [min_eq_left hcx, min_eq_right (le_of_not_ge hcy), abs_le]
      constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]
    · rw [min_eq_right (le_of_not_ge hcx), min_eq_left hcy, abs_le]
      constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]
    · simp [min_eq_right (le_of_not_ge hcx), min_eq_right (le_of_not_ge hcy)]
  exact (hmax 0 _ _).trans (hmin 1 a b)

private lemma intervalIntegrable_pi₂ {α β : Type*} [Fintype α] [Fintype β]
    {f : ℝ → α → β → ℝ} {a b : ℝ}
    (hf : ∀ i j, IntervalIntegrable (fun t => f t i j) volume a b) :
    IntervalIntegrable f volume a b :=
  ⟨MeasureTheory.Integrable.of_eval fun i => MeasureTheory.Integrable.of_eval fun j => (hf i j).1,
   MeasureTheory.Integrable.of_eval fun i => MeasureTheory.Integrable.of_eval fun j => (hf i j).2⟩

private lemma eval_intervalIntegral₂ {α β : Type*} [Fintype α] [Fintype β]
    {f : ℝ → α → β → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) (i : α) (j : β) :
    (∫ t in a..b, f t) i j = ∫ t in a..b, f t i j := by
  let L : (α → β → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : β => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => β → ℝ) i)
  exact (L.intervalIntegral_comp_comm hf).symm

private noncomputable def foiUc (m : Model ι) (z : ι → Fin 6 → ℝ) (g : ι) : ℝ :=
  ∑ j : ι, (m.betaUU g j * clampUnit (z j 1) + m.betaUV g j * clampUnit (z j 4))

private noncomputable def foiVc (m : Model ι) (z : ι → Fin 6 → ℝ) (g : ι) : ℝ :=
  ∑ j : ι, (m.betaVU g j * clampUnit (z j 1) + m.betaVV g j * clampUnit (z j 4))

private noncomputable def modelInitState (m : Model ι) (g : ι) : Fin 6 → ℝ
  | 0 => m.initialS g / m.size g
  | 1 => m.initialI g
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0

private noncomputable def modelClampedRhs (m : Model ι) (u : ι → ℝ → ℝ) (t : ℝ)
    (z : ι → Fin 6 → ℝ) (g : ι) : Fin 6 → ℝ
  | 0 => -(foiUc m z g * clampUnit (z g 0))
  | 1 => foiUc m z g * ((m.size g - doses (u g) (max t 0)) * clampUnit (z g 0)) -
      m.muU g * z g 1
  | 2 => m.muU g * z g 1
  | 3 => -(foiVc m z g * clampUnit (z g 3)) + u g (max t 0) * clampUnit (z g 0)
  | 4 => foiVc m z g * clampUnit (z g 3) - m.muV g * z g 4
  | 5 => m.muV g * z g 4

private lemma foiUc_nonneg {m : Model ι} (hm : m.Valid) (z : ι → Fin 6 → ℝ) (g : ι) :
    0 ≤ foiUc m z g ∧ 0 ≤ foiVc m z g := by
  constructor <;> refine Finset.sum_nonneg fun j _ => ?_
  · have hp := hm.protection g j
    have huv : 0 ≤ m.betaUV g j := hp.1.trans hp.2.1
    have huu : 0 ≤ m.betaUU g j := huv.trans hp.2.2.2.1
    exact add_nonneg (mul_nonneg huu (clampUnit_nonneg _))
      (mul_nonneg huv (clampUnit_nonneg _))
  · have hp := hm.protection g j
    have hvu : 0 ≤ m.betaVU g j := hp.1.trans hp.2.2.1
    exact add_nonneg (mul_nonneg hvu (clampUnit_nonneg _))
      (mul_nonneg hp.1 (clampUnit_nonneg _))

private lemma modelClampedRhs_lipschitz {m : Model ι} (hm : m.Valid) {u : ι → ℝ → ℝ}
    (hu : RateAdmissible m u) :
    ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, 0 ≤ t → ∀ z₁ z₂ : ι → Fin 6 → ℝ,
      ‖modelClampedRhs m u t z₁ - modelClampedRhs m u t z₂‖ ≤ L * ‖z₁ - z₂‖ := by
  let Bβ : ℝ := ∑ g : ι, ∑ j : ι, (m.betaUU g j + m.betaUV g j)
  have hBβ_nn : 0 ≤ Bβ := Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun j _ => by
    have hp := hm.protection g j
    have huv : 0 ≤ m.betaUV g j := hp.1.trans hp.2.1
    have huu : 0 ≤ m.betaUU g j := huv.trans hp.2.2.2.1
    linarith
  let K : ℝ := ∑ g : ι, max (Classical.choose (hu.bounded g)) 0
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun g _ => le_max_right _ _
  have hu_bd : ∀ g s, |u g s| ≤ K := fun g s => by
    have hg := Classical.choose_spec (hu.bounded g) s
    exact hg.trans ((le_max_left _ _).trans (Finset.single_le_sum
      (fun j _ => le_max_right (Classical.choose (hu.bounded j)) 0) (Finset.mem_univ g)))
  let μmax : ℝ := ∑ g : ι, (m.muU g + m.muV g)
  have hμmax_nn : 0 ≤ μmax := Finset.sum_nonneg fun g _ => by
    have hmuU := (hm.removal g).1
    have hmuV := hmuU.trans_le (hm.removal g).2
    linarith
  let L : ℝ := 2 * Bβ + K + μmax + 1
  have hL_pos : 0 < L := by positivity
  refine ⟨L, hL_pos, fun t ht z₁ z₂ => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL_pos.le (norm_nonneg _))]
  intro g
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL_pos.le (norm_nonneg _))]
  have hcoord : ∀ j : ι, ∀ k : Fin 6, |z₁ j k - z₂ j k| ≤ ‖z₁ - z₂‖ := fun j k => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm ((z₁ - z₂) j) k).trans (norm_le_pi_norm (z₁ - z₂) j)
  have hBβ_g : ∑ j : ι, (m.betaUU g j + m.betaUV g j) ≤ Bβ :=
    Finset.single_le_sum (f := fun g' => ∑ j : ι, (m.betaUU g' j + m.betaUV g' j))
      (fun g' _ => Finset.sum_nonneg fun j _ => by
        have hp := hm.protection g' j
        have huv : 0 ≤ m.betaUV g' j := hp.1.trans hp.2.1
        have huu : 0 ≤ m.betaUU g' j := huv.trans hp.2.2.2.1
        linarith)
      (Finset.mem_univ g)
  have hfoiU_bd : ∀ z, |foiUc m z g| ≤ Bβ := fun z => by
    rw [abs_of_nonneg (foiUc_nonneg hm z g).1]
    refine (Finset.sum_le_sum fun j _ => ?_).trans hBβ_g
    have hp := hm.protection g j
    have huv : 0 ≤ m.betaUV g j := hp.1.trans hp.2.1
    have huu : 0 ≤ m.betaUU g j := huv.trans hp.2.2.2.1
    exact add_le_add (mul_le_of_le_one_right huu (clampUnit_le_one _))
      (mul_le_of_le_one_right huv (clampUnit_le_one _))
  have hfoiV_bd : ∀ z, |foiVc m z g| ≤ Bβ := fun z => by
    rw [abs_of_nonneg (foiUc_nonneg hm z g).2]
    refine (Finset.sum_le_sum fun j _ => ?_).trans hBβ_g
    have hp := hm.protection g j
    have hvv : 0 ≤ m.betaVV g j := hp.1
    have hvu : 0 ≤ m.betaVU g j := hvv.trans hp.2.2.1
    have hvu_uu : m.betaVU g j ≤ m.betaUU g j := hp.2.2.2.2
    have hvv_uv : m.betaVV g j ≤ m.betaUV g j := hp.2.1
    exact add_le_add
      ((mul_le_of_le_one_right hvu (clampUnit_le_one _)).trans hvu_uu)
      ((mul_le_of_le_one_right hvv (clampUnit_le_one _)).trans hvv_uv)
  have hfoiU_lip : |foiUc m z₁ g - foiUc m z₂ g| ≤ Bβ * ‖z₁ - z₂‖ := by
    unfold foiUc
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ j : ι, |m.betaUU g j * clampUnit (z₁ j 1) + m.betaUV g j * clampUnit (z₁ j 4) -
          (m.betaUU g j * clampUnit (z₂ j 1) + m.betaUV g j * clampUnit (z₂ j 4))|
          ≤ ∑ j : ι, (m.betaUU g j + m.betaUV g j) * ‖z₁ - z₂‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hp := hm.protection g j
            have huv : 0 ≤ m.betaUV g j := hp.1.trans hp.2.1
            have huu : 0 ≤ m.betaUU g j := huv.trans hp.2.2.2.1
            rw [show m.betaUU g j * clampUnit (z₁ j 1) + m.betaUV g j * clampUnit (z₁ j 4) -
                (m.betaUU g j * clampUnit (z₂ j 1) + m.betaUV g j * clampUnit (z₂ j 4)) =
                m.betaUU g j * (clampUnit (z₁ j 1) - clampUnit (z₂ j 1)) +
                  m.betaUV g j * (clampUnit (z₁ j 4) - clampUnit (z₂ j 4)) by ring]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg huu, abs_of_nonneg huv]
            have h1 := mul_le_mul_of_nonneg_left
              ((abs_clampUnit_sub_le _ _).trans (hcoord j 1)) huu
            have h4 := mul_le_mul_of_nonneg_left
              ((abs_clampUnit_sub_le _ _).trans (hcoord j 4)) huv
            linarith
      _ = (∑ j : ι, (m.betaUU g j + m.betaUV g j)) * ‖z₁ - z₂‖ := by rw [← Finset.sum_mul]
      _ ≤ Bβ * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hBβ_g (norm_nonneg _)
  have hfoiV_lip : |foiVc m z₁ g - foiVc m z₂ g| ≤ Bβ * ‖z₁ - z₂‖ := by
    unfold foiVc
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ j : ι, |m.betaVU g j * clampUnit (z₁ j 1) + m.betaVV g j * clampUnit (z₁ j 4) -
          (m.betaVU g j * clampUnit (z₂ j 1) + m.betaVV g j * clampUnit (z₂ j 4))|
          ≤ ∑ j : ι, (m.betaUU g j + m.betaUV g j) * ‖z₁ - z₂‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hp := hm.protection g j
            have hvv : 0 ≤ m.betaVV g j := hp.1
            have hvu : 0 ≤ m.betaVU g j := hvv.trans hp.2.2.1
            rw [show m.betaVU g j * clampUnit (z₁ j 1) + m.betaVV g j * clampUnit (z₁ j 4) -
                (m.betaVU g j * clampUnit (z₂ j 1) + m.betaVV g j * clampUnit (z₂ j 4)) =
                m.betaVU g j * (clampUnit (z₁ j 1) - clampUnit (z₂ j 1)) +
                  m.betaVV g j * (clampUnit (z₁ j 4) - clampUnit (z₂ j 4)) by ring]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hvu, abs_of_nonneg hvv]
            have h1 := mul_le_mul_of_nonneg_left
              ((abs_clampUnit_sub_le _ _).trans (hcoord j 1)) hvu
            have h4 := mul_le_mul_of_nonneg_left
              ((abs_clampUnit_sub_le _ _).trans (hcoord j 4)) hvv
            have h1' := h1.trans (mul_le_mul_of_nonneg_right hp.2.2.2.2 (norm_nonneg _))
            have h4' := h4.trans (mul_le_mul_of_nonneg_right hp.2.1 (norm_nonneg _))
            linarith
      _ = (∑ j : ι, (m.betaUU g j + m.betaUV g j)) * ‖z₁ - z₂‖ := by rw [← Finset.sum_mul]
      _ ≤ Bβ * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hBβ_g (norm_nonneg _)
  have hμU_le : m.muU g ≤ μmax := by
    have hsum : m.muU g + m.muV g ≤ μmax := Finset.single_le_sum (fun j _ =>
      add_nonneg (hm.removal j).1.le ((hm.removal j).1.le.trans (hm.removal j).2))
      (Finset.mem_univ g)
    linarith [(hm.removal g).1, (hm.removal g).2]
  have hμV_le : m.muV g ≤ μmax := by
    have hsum : m.muU g + m.muV g ≤ μmax := Finset.single_le_sum (fun j _ =>
      add_nonneg (hm.removal j).1.le ((hm.removal j).1.le.trans (hm.removal j).2))
      (Finset.mem_univ g)
    linarith [(hm.removal g).1, (hm.removal g).2]
  have hrem_nn : 0 ≤ m.size g - doses (u g) (max t 0) :=
    sub_nonneg.mpr (hu.groupCap g (max t 0) (le_max_right _ _))
  have hrem_le : m.size g - doses (u g) (max t 0) ≤ 1 := by
    have h1 := doses_nonneg (hu.nonneg g) (le_max_right t 0)
    have h2 := model_size_le_one hm g
    linarith
  have hprod_bound : ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁| ≤ Bβ → |a₁ - a₂| ≤ Bβ * ‖z₁ - z₂‖ →
      |b₂| ≤ 1 → |b₁ - b₂| ≤ ‖z₁ - z₂‖ →
      |a₁ * b₁ - a₂ * b₂| ≤ 2 * Bβ * ‖z₁ - z₂‖ := fun a₁ a₂ b₁ b₂ ha1 ha12 hb2 hb12 => by
    rw [show a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 := mul_le_mul ha1 hb12 (abs_nonneg _) hBβ_nn
    have t2 := mul_le_mul ha12 hb2 (abs_nonneg _) (mul_nonneg hBβ_nn (norm_nonneg _))
    linarith
  intro k
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
  fin_cases k
  · dsimp only [modelClampedRhs]
    rw [show -(foiUc m z₁ g * clampUnit (z₁ g 0)) - -(foiUc m z₂ g * clampUnit (z₂ g 0)) =
      -(foiUc m z₁ g * clampUnit (z₁ g 0) - foiUc m z₂ g * clampUnit (z₂ g 0)) by ring, abs_neg]
    have hpb := hprod_bound (foiUc m z₁ g) (foiUc m z₂ g) (clampUnit (z₁ g 0))
      (clampUnit (z₂ g 0)) (hfoiU_bd z₁) hfoiU_lip
      (by rw [abs_of_nonneg (clampUnit_nonneg _)]; exact clampUnit_le_one _)
      ((abs_clampUnit_sub_le _ _).trans (hcoord g 0))
    exact hpb.trans (by nlinarith [norm_nonneg (z₁ - z₂)])
  · dsimp only [modelClampedRhs]
    rw [show (foiUc m z₁ g * ((m.size g - doses (u g) (max t 0)) * clampUnit (z₁ g 0)) -
          m.muU g * z₁ g 1) -
        (foiUc m z₂ g * ((m.size g - doses (u g) (max t 0)) * clampUnit (z₂ g 0)) -
          m.muU g * z₂ g 1) =
        (foiUc m z₁ g * ((m.size g - doses (u g) (max t 0)) * clampUnit (z₁ g 0)) -
          foiUc m z₂ g * ((m.size g - doses (u g) (max t 0)) * clampUnit (z₂ g 0))) -
        m.muU g * (z₁ g 1 - z₂ g 1) by ring]
    refine (abs_sub _ _).trans ?_
    have hb2 : |(m.size g - doses (u g) (max t 0)) * clampUnit (z₂ g 0)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hrem_nn (clampUnit_nonneg _))]
      nlinarith [clampUnit_nonneg (z₂ g 0), clampUnit_le_one (z₂ g 0)]
    have hb12 : |(m.size g - doses (u g) (max t 0)) * clampUnit (z₁ g 0) -
        (m.size g - doses (u g) (max t 0)) * clampUnit (z₂ g 0)| ≤ ‖z₁ - z₂‖ := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hrem_nn]
      nlinarith [abs_nonneg (clampUnit (z₁ g 0) - clampUnit (z₂ g 0)),
        (abs_clampUnit_sub_le (z₁ g 0) (z₂ g 0)).trans (hcoord g 0)]
    have hpb := hprod_bound (foiUc m z₁ g) (foiUc m z₂ g) _ _ (hfoiU_bd z₁) hfoiU_lip hb2 hb12
    have hμ : |m.muU g * (z₁ g 1 - z₂ g 1)| ≤ μmax * ‖z₁ - z₂‖ := by
      rw [abs_mul, abs_of_nonneg (hm.removal g).1.le]
      exact mul_le_mul hμU_le (hcoord g 1) (abs_nonneg _) hμmax_nn
    nlinarith [norm_nonneg (z₁ - z₂)]
  · dsimp only [modelClampedRhs]
    rw [← mul_sub, abs_mul, abs_of_nonneg (hm.removal g).1.le]
    exact (mul_le_mul hμU_le (hcoord g 1) (abs_nonneg _) hμmax_nn).trans
      (by nlinarith [norm_nonneg (z₁ - z₂)])
  · dsimp only [modelClampedRhs]
    rw [show (-(foiVc m z₁ g * clampUnit (z₁ g 3)) + u g (max t 0) * clampUnit (z₁ g 0)) -
        (-(foiVc m z₂ g * clampUnit (z₂ g 3)) + u g (max t 0) * clampUnit (z₂ g 0)) =
        -(foiVc m z₁ g * clampUnit (z₁ g 3) - foiVc m z₂ g * clampUnit (z₂ g 3)) +
        u g (max t 0) * (clampUnit (z₁ g 0) - clampUnit (z₂ g 0)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul]
    have hpb := hprod_bound (foiVc m z₁ g) (foiVc m z₂ g) (clampUnit (z₁ g 3))
      (clampUnit (z₂ g 3)) (hfoiV_bd z₁) hfoiV_lip
      (by rw [abs_of_nonneg (clampUnit_nonneg _)]; exact clampUnit_le_one _)
      ((abs_clampUnit_sub_le _ _).trans (hcoord g 3))
    have hu_term : |u g (max t 0)| * |clampUnit (z₁ g 0) - clampUnit (z₂ g 0)| ≤
        K * ‖z₁ - z₂‖ :=
      mul_le_mul (hu_bd g (max t 0)) ((abs_clampUnit_sub_le _ _).trans (hcoord g 0))
        (abs_nonneg _) hK_nn
    nlinarith [norm_nonneg (z₁ - z₂)]
  · dsimp only [modelClampedRhs]
    rw [show (foiVc m z₁ g * clampUnit (z₁ g 3) - m.muV g * z₁ g 4) -
        (foiVc m z₂ g * clampUnit (z₂ g 3) - m.muV g * z₂ g 4) =
        (foiVc m z₁ g * clampUnit (z₁ g 3) - foiVc m z₂ g * clampUnit (z₂ g 3)) -
        m.muV g * (z₁ g 4 - z₂ g 4) by ring]
    refine (abs_sub _ _).trans ?_
    have hpb := hprod_bound (foiVc m z₁ g) (foiVc m z₂ g) (clampUnit (z₁ g 3))
      (clampUnit (z₂ g 3)) (hfoiV_bd z₁) hfoiV_lip
      (by rw [abs_of_nonneg (clampUnit_nonneg _)]; exact clampUnit_le_one _)
      ((abs_clampUnit_sub_le _ _).trans (hcoord g 3))
    have hμ : |m.muV g * (z₁ g 4 - z₂ g 4)| ≤ μmax * ‖z₁ - z₂‖ := by
      rw [abs_mul, abs_of_nonneg ((hm.removal g).1.le.trans (hm.removal g).2)]
      exact mul_le_mul hμV_le (hcoord g 4) (abs_nonneg _) hμmax_nn
    nlinarith [norm_nonneg (z₁ - z₂)]
  · dsimp only [modelClampedRhs]
    rw [← mul_sub, abs_mul, abs_of_nonneg ((hm.removal g).1.le.trans (hm.removal g).2)]
    exact (mul_le_mul hμV_le (hcoord g 4) (abs_nonneg _) hμmax_nn).trans
      (by nlinarith [norm_nonneg (z₁ - z₂)])

private lemma modelClampedRhs_coord_intervalIntegrable {m : Model ι} {u : ι → ℝ → ℝ}
    (hu : RateAdmissible m u) {T : ℝ} (hT : 0 ≤ T) {y : ℝ → ι → Fin 6 → ℝ}
    (hy : ContinuousOn y (Icc 0 T)) (g : ι) (k : Fin 6) :
    IntervalIntegrable (fun t => modelClampedRhs m u t (y t) g k) volume 0 T := by
  have hcoord : ∀ j : ι, ∀ i : Fin 6, ContinuousOn (fun t => y t j i) (Icc 0 T) := fun j i =>
    (continuous_apply i).comp_continuousOn ((continuous_apply j).comp_continuousOn hy)
  have hclamp : ∀ j : ι, ∀ i : Fin 6,
      ContinuousOn (fun t => clampUnit (y t j i)) (Icc 0 T) := fun j i =>
    (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn (hcoord j i)
  have hfoiU_c : ContinuousOn (fun t => foiUc m (y t) g) (Icc 0 T) :=
    continuousOn_finsetSum _ fun j _ =>
      (continuousOn_const.mul (hclamp j 1)).add (continuousOn_const.mul (hclamp j 4))
  have hfoiV_c : ContinuousOn (fun t => foiVc m (y t) g) (Icc 0 T) :=
    continuousOn_finsetSum _ fun j _ =>
      (continuousOn_const.mul (hclamp j 1)).add (continuousOn_const.mul (hclamp j 4))
  have hrem_c : ContinuousOn (fun t => m.size g - doses (u g) (max t 0)) (Icc 0 T) := by
    have hW := doses_continuousOn (fun r _ => (hu.integrable g).intervalIntegrable) hT
    exact continuousOn_const.sub (hW.congr fun t ht => by rw [max_eq_left ht.1])
  fin_cases k
  · have hc : ContinuousOn (fun t => modelClampedRhs m u t (y t) g 0) (uIcc 0 T) := by
      rw [uIcc_of_le hT]; exact (hfoiU_c.mul (hclamp g 0)).neg
    exact hc.intervalIntegrable
  · have hc : ContinuousOn (fun t => modelClampedRhs m u t (y t) g 1) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact (hfoiU_c.mul (hrem_c.mul (hclamp g 0))).sub (continuousOn_const.mul (hcoord g 1))
    exact hc.intervalIntegrable
  · have hc : ContinuousOn (fun t => modelClampedRhs m u t (y t) g 2) (uIcc 0 T) := by
      rw [uIcc_of_le hT]; exact continuousOn_const.mul (hcoord g 1)
    exact hc.intervalIntegrable
  · have h1 : IntervalIntegrable (fun t => -(foiVc m (y t) g * clampUnit (y t g 3))) volume 0 T :=
      (by rw [uIcc_of_le hT]; exact (hfoiV_c.mul (hclamp g 3)).neg :
        ContinuousOn _ (uIcc 0 T)).intervalIntegrable
    have h2_raw : IntervalIntegrable (fun t => u g t * clampUnit (y t g 0)) volume 0 T :=
      (hu.integrable g).intervalIntegrable.mul_continuousOn
        (by rw [uIcc_of_le hT]; exact hclamp g 0)
    have h2 : IntervalIntegrable (fun t => u g (max t 0) * clampUnit (y t g 0)) volume 0 T := by
      refine h2_raw.congr_uIoo fun t ht => ?_
      rw [uIoo_of_le hT] at ht
      rw [max_eq_left ht.1.le]
    exact h1.add h2
  · have hc : ContinuousOn (fun t => modelClampedRhs m u t (y t) g 4) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact (hfoiV_c.mul (hclamp g 3)).sub (continuousOn_const.mul (hcoord g 4))
    exact hc.intervalIntegrable
  · have hc : ContinuousOn (fun t => modelClampedRhs m u t (y t) g 5) (uIcc 0 T) := by
      rw [uIcc_of_le hT]; exact continuousOn_const.mul (hcoord g 4)
    exact hc.intervalIntegrable

private lemma modelClampedRhs_intervalIntegrable {m : Model ι} {u : ι → ℝ → ℝ}
    (hu : RateAdmissible m u) {T : ℝ} (hT : 0 ≤ T) {y : ℝ → ι → Fin 6 → ℝ}
    (hy : ContinuousOn y (Icc 0 T)) :
    IntervalIntegrable (fun t => modelClampedRhs m u t (y t)) volume 0 T :=
  intervalIntegrable_pi₂ fun g k => modelClampedRhs_coord_intervalIntegrable hu hT hy g k

private noncomputable def picardSeq (m : Model ι) (u : ι → ℝ → ℝ) :
    ℕ → ℝ → ι → Fin 6 → ℝ
  | 0, _ => modelInitState m
  | n + 1, t => modelInitState m + ∫ s in (0 : ℝ)..t, modelClampedRhs m u s (picardSeq m u n s)

private lemma picard_solve_on_Icc {m : Model ι} (hm : m.Valid) {u : ι → ℝ → ℝ}
    (hu : RateAdmissible m u) {T : ℝ} (hT : 0 ≤ T) :
    ∃ z : ℝ → ι → Fin 6 → ℝ, ContinuousOn z (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T,
        z t = modelInitState m + ∫ s in (0 : ℝ)..t, modelClampedRhs m u s (z s) := by
  obtain ⟨L, hL, hLip⟩ := modelClampedRhs_lipschitz hm hu
  let z₀ : ι → Fin 6 → ℝ := modelInitState m
  have h0_zero : ∀ s, modelClampedRhs m u s 0 = 0 := fun s => by
    ext g k
    fin_cases k <;> simp [modelClampedRhs, foiUc, foiVc, clampUnit]
  have hz0_bd : ∀ s, 0 ≤ s → ‖modelClampedRhs m u s z₀‖ ≤ L * ‖z₀‖ + 1 := fun s hs => by
    have h1 := hLip s hs z₀ 0
    rw [h0_zero s, sub_zero, sub_zero] at h1
    linarith
  let M₀ : ℝ := L * ‖z₀‖ + 1
  have hM₀_nn : 0 ≤ M₀ := by positivity
  let seq : ℕ → ℝ → ι → Fin 6 → ℝ := picardSeq m u
  have hseq_prop : ∀ n : ℕ, ContinuousOn (seq n) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T,
        ‖seq (n + 1) t - seq n t‖ ≤ M₀ * L ^ n * |t| ^ (n + 1) / (n + 1).factorial := by
    intro n
    induction n with
    | zero =>
        refine ⟨continuousOn_const, fun t ht => ?_⟩
        change ‖(z₀ + ∫ s in (0 : ℝ)..t, modelClampedRhs m u s z₀) - z₀‖ ≤ _
        rw [add_sub_cancel_left, pow_zero, mul_one, Nat.factorial_one, Nat.cast_one, div_one]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M₀)
          (f := fun s => modelClampedRhs m u s z₀) (a := 0) (b := t) fun s hs => by
            rw [uIoc_of_le ht.1] at hs
            exact hz0_bd s hs.1.le
        simpa [sub_zero, pow_one] using hbd
    | succ n ih =>
        have hint : IntervalIntegrable (fun s => modelClampedRhs m u s (seq n s)) volume 0 T :=
          modelClampedRhs_intervalIntegrable hu hT ih.1
        have hcont : ContinuousOn (seq (n + 1)) (Icc 0 T) := by
          refine continuousOn_const.add ?_
          simpa only [uIcc_of_le hT] using
            intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
        refine ⟨hcont, fun t ht => ?_⟩
        have hint_next :
            IntervalIntegrable (fun s => modelClampedRhs m u s (seq (n + 1) s)) volume 0 T :=
          modelClampedRhs_intervalIntegrable hu hT hcont
        have hdiff : seq (n + 2) t - seq (n + 1) t =
            ∫ s in (0 : ℝ)..t,
              (modelClampedRhs m u s (seq (n + 1) s) - modelClampedRhs m u s (seq n s)) := by
          change (z₀ + ∫ s in (0 : ℝ)..t, modelClampedRhs m u s (seq (n + 1) s)) -
            (z₀ + ∫ s in (0 : ℝ)..t, modelClampedRhs m u s (seq n s)) = _
          rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
            (hint_next.mono_set (by
              rw [uIcc_of_le ht.1, uIcc_of_le hT]
              exact Icc_subset_Icc le_rfl ht.2))
            (hint.mono_set (by
              rw [uIcc_of_le ht.1, uIcc_of_le hT]
              exact Icc_subset_Icc le_rfl ht.2))]
        rw [hdiff]
        have hint_sub : IntervalIntegrable (fun s =>
            modelClampedRhs m u s (seq (n + 1) s) - modelClampedRhs m u s (seq n s))
            volume 0 t :=
          (hint_next.mono_set (by
            rw [uIcc_of_le ht.1, uIcc_of_le hT]
            exact Icc_subset_Icc le_rfl ht.2)).sub
            (hint.mono_set (by
              rw [uIcc_of_le ht.1, uIcc_of_le hT]
              exact Icc_subset_Icc le_rfl ht.2))
        have hint_maj : IntervalIntegrable (fun s : ℝ =>
            (M₀ * L ^ (n + 1)) * |s - 0| ^ (n + 1) / ((n + 1).factorial : ℝ)) volume 0 t := by
          have hc : Continuous (fun s : ℝ =>
              (M₀ * L ^ (n + 1)) * |s - 0| ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
            (continuous_const.mul
              ((continuous_abs.comp (continuous_id.sub continuous_const)).pow
                (n + 1))).div_const _
          exact hc.intervalIntegrable 0 t
        calc
          ‖∫ s in (0 : ℝ)..t,
              modelClampedRhs m u s (seq (n + 1) s) - modelClampedRhs m u s (seq n s)‖
              ≤ ∫ s in (0 : ℝ)..t,
                  ‖modelClampedRhs m u s (seq (n + 1) s) - modelClampedRhs m u s (seq n s)‖ :=
                intervalIntegral.norm_integral_le_integral_norm ht.1
          _ ≤ ∫ s in (0 : ℝ)..t, (M₀ * L ^ (n + 1)) * |s - 0| ^ (n + 1) / (n + 1).factorial := by
                refine intervalIntegral.integral_mono_on ht.1 hint_sub.norm hint_maj fun s hs => ?_
                have h1 := hLip s hs.1 (seq (n + 1) s) (seq n s)
                have h2 := ih.2 s ⟨hs.1, hs.2.trans ht.2⟩
                rw [sub_zero]
                calc
                  ‖modelClampedRhs m u s (seq (n + 1) s) - modelClampedRhs m u s (seq n s)‖
                      ≤ L * ‖seq (n + 1) s - seq n s‖ := h1
                  _ ≤ L * (M₀ * L ^ n * |s| ^ (n + 1) / (n + 1).factorial) :=
                      mul_le_mul_of_nonneg_left h2 hL.le
                  _ = M₀ * L ^ (n + 1) * |s| ^ (n + 1) / (n + 1).factorial := by
                      rw [pow_succ]; ring
          _ = ∫ s in Set.uIoc 0 t, (M₀ * L ^ (n + 1)) * |s - 0| ^ (n + 1) / (n + 1).factorial := by
                rw [intervalIntegral.integral_of_le ht.1, uIoc_of_le ht.1]
          _ = M₀ * L ^ (n + 1) * |t - 0| ^ (n + 2) / (n + 2).factorial :=
                MathlibExt.Analysis.ODE.PicardIterationWanted.picard_integral_majorant
                  0 t (M₀ * L ^ (n + 1)) (by positivity) (n + 1)
          _ = M₀ * L ^ (n + 1) * |t| ^ (n + 2) / (n + 2).factorial := by rw [sub_zero]
  let z_lim : ℝ → ι → Fin 6 → ℝ := fun t => z₀ + ∑' n : ℕ, (seq (n + 1) t - seq n t)
  have hu_maj : ∀ n t, t ∈ Icc 0 T →
      ‖seq (n + 1) t - seq n t‖ ≤ M₀ * T * (L * T) ^ n / n.factorial := fun n t ht =>
    ((hseq_prop n).2 t ht).trans
      (MathlibExt.Analysis.ODE.PicardIterationWanted.picard_estimate_le_majorant M₀ L T t
        hM₀_nn hL.le hT (by rw [abs_of_nonneg ht.1]; exact ht.2) n)
  have hsum_unif : TendstoUniformlyOn
      (fun N t => ∑ n ∈ Finset.range N, (seq (n + 1) t - seq n t))
      (fun t => ∑' n : ℕ, (seq (n + 1) t - seq n t)) atTop (Icc 0 T) :=
    tendstoUniformlyOn_tsum_nat
      (MathlibExt.Analysis.ODE.PicardIterationWanted.picard_majorant_summable M₀ L T) hu_maj
  have hseq_unif : TendstoUniformlyOn seq z_lim atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff] at hsum_unif ⊢
    intro ε hε
    filter_upwards [hsum_unif ε hε] with N hN t ht
    have htele : z₀ + ∑ n ∈ Finset.range N, (seq (n + 1) t - seq n t) = seq N t := by
      rw [Finset.sum_range_sub (fun k => seq k t) N]
      dsimp only [seq, picardSeq]
      abel
    simpa [z_lim, ← htele, dist_eq_norm, add_sub_add_left_eq_sub] using hN t ht
  have hz_cont : ContinuousOn z_lim (Icc 0 T) :=
    hseq_unif.continuousOn (Eventually.of_forall fun n => (hseq_prop n).1).frequently
  have hz_int : IntervalIntegrable (fun s => modelClampedRhs m u s (z_lim s)) volume 0 T :=
    modelClampedRhs_intervalIntegrable hu hT hz_cont
  refine ⟨z_lim, hz_cont, fun t ht => ?_⟩
  have h_lhs : Tendsto (fun n => seq (n + 1) t) atTop (𝓝 (z_lim t)) :=
    (hseq_unif.tendsto_at ht).comp (tendsto_add_atTop_nat 1)
  have h_rhs : Tendsto (fun n => z₀ + ∫ s in (0 : ℝ)..t, modelClampedRhs m u s (seq n s))
      atTop (𝓝 (z₀ + ∫ s in (0 : ℝ)..t, modelClampedRhs m u s (z_lim s))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hseq_unif) (ε / (L * (T + 1))) (by positivity))
    refine ⟨N, fun n hn => ?_⟩
    have hint_n : IntervalIntegrable (fun s => modelClampedRhs m u s (seq n s)) volume 0 t :=
      (modelClampedRhs_intervalIntegrable hu hT (hseq_prop n).1).mono_set
        (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2)
    have hint_l : IntervalIntegrable (fun s => modelClampedRhs m u s (z_lim s)) volume 0 t :=
      hz_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2)
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint_n hint_l]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := L * (ε / (L * (T + 1))))
      (f := fun s => modelClampedRhs m u s (seq n s) - modelClampedRhs m u s (z_lim s))
      (a := 0) (b := t) fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        have h1 := hLip s hs.1.le (seq n s) (z_lim s)
        have h2 := hN n hn s ⟨hs.1.le, hs.2.trans ht.2⟩
        rw [dist_comm, dist_eq_norm] at h2
        exact h1.trans (mul_le_mul_of_nonneg_left h2.le hL.le)
    rw [sub_zero, abs_of_nonneg ht.1] at hbd
    have hlt : L * (ε / (L * (T + 1))) * t < ε := by
      have ht_lt : t < T + 1 := by linarith [ht.2]
      have hpos : 0 < L * (ε / (L * (T + 1))) := by positivity
      calc
        L * (ε / (L * (T + 1))) * t < L * (ε / (L * (T + 1))) * (T + 1) :=
            mul_lt_mul_of_pos_left ht_lt hpos
        _ = ε := by field_simp
    exact hbd.trans_lt hlt
  have h_eq : ∀ n, seq (n + 1) t = z₀ + ∫ s in (0 : ℝ)..t, modelClampedRhs m u s (seq n s) :=
    fun _ => rfl
  simp_rw [h_eq] at h_lhs
  exact tendsto_nhds_unique h_lhs h_rhs

private lemma picard_unique_on_Icc {m : Model ι} (hm : m.Valid) {u : ι → ℝ → ℝ}
    (hu : RateAdmissible m u) {T : ℝ} (hT : 0 ≤ T) {z₁ z₂ : ℝ → ι → Fin 6 → ℝ}
    (hc₁ : ContinuousOn z₁ (Icc 0 T)) (hc₂ : ContinuousOn z₂ (Icc 0 T))
    (h1 : ∀ t ∈ Icc 0 T,
      z₁ t = modelInitState m + ∫ s in (0 : ℝ)..t, modelClampedRhs m u s (z₁ s))
    (h2 : ∀ t ∈ Icc 0 T,
      z₂ t = modelInitState m + ∫ s in (0 : ℝ)..t, modelClampedRhs m u s (z₂ s)) :
    EqOn z₁ z₂ (Icc 0 T) := by
  obtain ⟨L, hL, hLip⟩ := modelClampedRhs_lipschitz hm hu
  let δ : ℝ → ℝ := fun t => ‖z₁ t - z₂ t‖
  have hδ_cont : ContinuousOn δ (Icc 0 T) := (hc₁.sub hc₂).norm
  have hi₁ := modelClampedRhs_intervalIntegrable hu hT hc₁
  have hi₂ := modelClampedRhs_intervalIntegrable hu hT hc₂
  have hgron : ∀ t ∈ Icc 0 T, δ t ≤ 0 + L * ∫ s in (0 : ℝ)..t, δ s := fun t ht => by
    have hsub : z₁ t - z₂ t =
        ∫ s in (0 : ℝ)..t, (modelClampedRhs m u s (z₁ s) - modelClampedRhs m u s (z₂ s)) := by
      rw [h1 t ht, h2 t ht, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        (hi₁.mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2))
        (hi₂.mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2))]
    have hint_sub : IntervalIntegrable (fun s =>
        modelClampedRhs m u s (z₁ s) - modelClampedRhs m u s (z₂ s)) volume 0 t :=
      (hi₁.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2)).sub
        (hi₂.mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2))
    have hint_L : IntervalIntegrable (fun s => L * δ s) volume 0 t :=
      ((uIcc_of_le ht.1 ▸
        (hδ_cont.mono (Icc_subset_Icc le_rfl ht.2))).intervalIntegrable).const_mul L
    calc
      δ t = ‖z₁ t - z₂ t‖ := rfl
      _ = ‖∫ s in (0 : ℝ)..t,
            (modelClampedRhs m u s (z₁ s) - modelClampedRhs m u s (z₂ s))‖ := by rw [hsub]
      _ ≤ ∫ s in (0 : ℝ)..t,
            ‖modelClampedRhs m u s (z₁ s) - modelClampedRhs m u s (z₂ s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, L * δ s :=
          intervalIntegral.integral_mono_on ht.1 hint_sub.norm hint_L fun s hs => hLip s hs.1 _ _
      _ = 0 + L * ∫ s in (0 : ℝ)..t, δ s := by rw [zero_add, intervalIntegral.integral_const_mul]
  intro t ht
  have hle := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral hL.le
    hδ_cont.integrableOn_Icc (fun _ _ => norm_nonneg _) hgron t ht
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Existence of a global solution `x : ℝ → ι → Mass` to `m.Solves u x` for any `RateAdmissible`
rate profile `u`, obtained by gluing clamped Picard solutions on `[0, N]` and verifying
positivity, mass conservation, and the original `susceptibleDoses` flow equation. -/
private lemma exists_solves_of_rateAdmissible {m : Model ι} (hm : m.Valid) {u : ι → ℝ → ℝ}
    (hu : RateAdmissible m u) : ∃ x : ℝ → ι → Mass, m.Solves u x := by
  let zN (N : ℕ) : ℝ → ι → Fin 6 → ℝ :=
    Classical.choose (picard_solve_on_Icc hm hu (Nat.cast_nonneg N))
  have hzN_spec (N : ℕ) :=
    Classical.choose_spec (picard_solve_on_Icc hm hu (Nat.cast_nonneg N))
  let z : ℝ → ι → Fin 6 → ℝ := fun t => zN (Nat.ceil (max t 0)) t
  have hz_agree : ∀ (N : ℕ) {t : ℝ}, t ∈ Icc 0 (N : ℝ) → z t = zN N t := by
    intro N t ht
    let M := Nat.ceil (max t 0)
    have hM_le : M ≤ N := Nat.ceil_le.mpr (by rw [max_eq_left ht.1]; exact ht.2)
    have hM_cast : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hM_le
    have hmemM : t ∈ Icc 0 (M : ℝ) :=
      ⟨ht.1, (le_max_left t 0).trans (Nat.le_ceil _)⟩
    exact picard_unique_on_Icc hm hu (Nat.cast_nonneg M) (hzN_spec M).1
      ((hzN_spec N).1.mono (Icc_subset_Icc le_rfl hM_cast)) (hzN_spec M).2
      (fun s hs => (hzN_spec N).2 s ⟨hs.1, hs.2.trans hM_cast⟩) hmemM
  have hz_cont : ∀ T ≥ 0, ContinuousOn z (Icc 0 T) := fun T hT => by
    let N := Nat.ceil T
    have hTN : T ≤ N := Nat.le_ceil T
    exact ((hzN_spec N).1.mono (Icc_subset_Icc le_rfl hTN)).congr
      fun s hs => hz_agree N ⟨hs.1, hs.2.trans hTN⟩
  have hz_int : ∀ T ≥ 0,
      IntervalIntegrable (fun s => modelClampedRhs m u s (z s)) volume 0 T :=
    fun T hT => modelClampedRhs_intervalIntegrable hu hT (hz_cont T hT)
  have hz_eq : ∀ t ≥ 0,
      z t = modelInitState m + ∫ s in (0 : ℝ)..t, modelClampedRhs m u s (z s) := by
    intro t ht
    let N := Nat.ceil t
    have htN : t ≤ N := Nat.le_ceil t
    have h1 := hz_agree N ⟨ht, htN⟩
    have h2 := (hzN_spec N).2 t ⟨ht, htN⟩
    have hintN := modelClampedRhs_intervalIntegrable hu (Nat.cast_nonneg N) (hzN_spec N).1
    have hint_eq : ∫ s in (0 : ℝ)..t, modelClampedRhs m u s (zN N s) =
        ∫ s in (0 : ℝ)..t, modelClampedRhs m u s (z s) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht] at hs
        rw [hz_agree N ⟨hs.1, hs.2.trans htN⟩]
    dsimp only [zN] at h1 h2 hintN hint_eq
    rw [h1, h2, hint_eq]
  have hz_coord_eq : ∀ t ≥ 0, ∀ g k,
      z t g k = modelInitState m g k + ∫ s in (0 : ℝ)..t, modelClampedRhs m u s (z s) g k := by
    intro t ht g k
    have hint := (hz_int t ht)
    have heval := eval_intervalIntegral₂ hint g k
    have h0 := congrFun (congrFun (hz_eq t ht) g) k
    dsimp only [Pi.add_apply] at h0
    rwa [heval] at h0
  -- Prove bounds: `0 ≤ z t g 0 ≤ 1` and `0 ≤ z t g k` for `k = 1..5`
  have hcoord_cont : ∀ T ≥ 0, ∀ g k, ContinuousOn (fun t => z t g k) (Icc 0 T) :=
    fun T hT g k =>
      (continuous_apply k).comp_continuousOn ((continuous_apply g).comp_continuousOn (hz_cont T hT))
  have hcoord_int : ∀ T ≥ 0, ∀ g k,
      IntegrableOn (fun s => modelClampedRhs m u s (z s) g k) (Icc 0 T) volume :=
    fun T hT g k => (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
      (modelClampedRhs_coord_intervalIntegrable hu hT (hz_cont T hT) g k)
  have hnonneg_coord : ∀ g k, 0 ≤ z 0 g k →
      (∀ r ≥ 0, z r g k < 0 → 0 ≤ modelClampedRhs m u r (z r) g k) →
      ∀ t ≥ 0, 0 ≤ z t g k := by
    intro g k h0 hsign T hT
    have hle := MathlibExt.Analysis.ODE.neg_integral_le_of_integral_eq
      (y := fun t => z t g k) (f := fun s => modelClampedRhs m u s (z s) g k)
      (g := fun _ => (0 : ℝ)) (a := 0) (b := T)
      (hcoord_cont T hT g k)
      (by simpa [hz_coord_eq 0 le_rfl g k] using h0)
      (hcoord_int T hT g k) integrableOn_zero (fun _ _ => le_rfl)
      (fun t ht => by
        rw [hz_coord_eq t ht.1 g k]
        congr 1
        rw [hz_coord_eq 0 le_rfl g k, intervalIntegral.integral_same, add_zero])
      (fun r hr hlt => by simpa only [neg_zero] using hsign r hr.1 hlt)
      ⟨hT, le_rfl⟩
    simpa only [intervalIntegral.integral_zero, neg_zero] using hle
  have hz_0_nn : ∀ t ≥ 0, ∀ g, 0 ≤ z t g 0 := fun t ht g =>
    hnonneg_coord g 0
      (by rw [hz_coord_eq 0 le_rfl g 0, intervalIntegral.integral_same, add_zero]
          exact div_nonneg (hm.initial g).1 (model_size_nonneg hm g))
      (fun r _ hlt => by
        dsimp only [modelClampedRhs]
        rw [clampUnit_eq_zero_of_neg hlt, mul_zero, neg_zero])
      t ht
  have hz_0_le : ∀ t ≥ 0, ∀ g, z t g 0 ≤ 1 := fun T hT g => by
    have hle := MathlibExt.Analysis.ODE.neg_integral_le_of_integral_eq
      (y := fun t => 1 - z t g 0) (f := fun s => -modelClampedRhs m u s (z s) g 0)
      (g := fun _ => (0 : ℝ)) (a := 0) (b := T)
      (continuousOn_const.sub (hcoord_cont T hT g 0))
      (by
        rw [hz_coord_eq 0 le_rfl g 0, intervalIntegral.integral_same, add_zero]
        dsimp only [modelInitState]
        by_cases hN0 : m.size g = 0
        · simp [hN0]
        · have hNpos : 0 < m.size g := lt_of_le_of_ne (model_size_nonneg hm g) (Ne.symm hN0)
          rw [sub_nonneg, div_le_one hNpos]
          linarith [(hm.initial g).2.1, (hm.initial g).2.2])
      (hcoord_int T hT g 0).neg integrableOn_zero (fun _ _ => le_rfl)
      (fun t ht => by
        rw [hz_coord_eq 0 le_rfl g 0, hz_coord_eq t ht.1 g 0,
          intervalIntegral.integral_same, add_zero, intervalIntegral.integral_neg]
        ring)
      (fun r _ hlt => by
        have h1 : 1 < z r g 0 := by linarith
        dsimp only [modelClampedRhs]
        rw [clampUnit_eq_one_of_one_lt h1, mul_one, neg_neg, neg_zero]
        exact (foiUc_nonneg hm (z r) g).1)
      ⟨hT, le_rfl⟩
    simp only [intervalIntegral.integral_zero, neg_zero, sub_nonneg] at hle
    exact hle
  have hz_1_nn : ∀ t ≥ 0, ∀ g, 0 ≤ z t g 1 := fun t ht g =>
    hnonneg_coord g 1
      (by rw [hz_coord_eq 0 le_rfl g 1, intervalIntegral.integral_same, add_zero]
          exact (hm.initial g).2.1)
      (fun r hr hlt => by
        dsimp only [modelClampedRhs]
        have hrem : 0 ≤ m.size g - doses (u g) (max r 0) :=
          sub_nonneg.mpr (hu.groupCap g (max r 0) (le_max_right _ _))
        have h1 : 0 ≤ foiUc m (z r) g *
            ((m.size g - doses (u g) (max r 0)) * clampUnit (z r g 0)) :=
          mul_nonneg (foiUc_nonneg hm (z r) g).1 (mul_nonneg hrem (clampUnit_nonneg _))
        nlinarith [(hm.removal g).1])
      t ht
  have hz_3_nn : ∀ t ≥ 0, ∀ g, 0 ≤ z t g 3 := fun t ht g =>
    hnonneg_coord g 3
      (by rw [hz_coord_eq 0 le_rfl g 3, intervalIntegral.integral_same, add_zero]; rfl)
      (fun r hr hlt => by
        dsimp only [modelClampedRhs]
        rw [clampUnit_eq_zero_of_neg hlt, mul_zero, neg_zero, zero_add]
        exact mul_nonneg (hu.nonneg g (max r 0) (le_max_right _ _)) (clampUnit_nonneg _))
      t ht
  have hz_4_nn : ∀ t ≥ 0, ∀ g, 0 ≤ z t g 4 := fun t ht g =>
    hnonneg_coord g 4
      (by rw [hz_coord_eq 0 le_rfl g 4, intervalIntegral.integral_same, add_zero]; rfl)
      (fun r _ hlt => by
        dsimp only [modelClampedRhs]
        have h1 : 0 ≤ foiVc m (z r) g * clampUnit (z r g 3) :=
          mul_nonneg (foiUc_nonneg hm (z r) g).2 (clampUnit_nonneg _)
        have hmuV : 0 ≤ m.muV g := ((hm.removal g).1.trans_le (hm.removal g).2).le
        nlinarith)
      t ht
  have hz_2_nn : ∀ t ≥ 0, ∀ g, 0 ≤ z t g 2 := fun t ht g => by
    rw [hz_coord_eq t ht g 2]
    dsimp only [modelInitState, modelClampedRhs]
    rw [zero_add]
    exact intervalIntegral.integral_nonneg ht fun r hr =>
      mul_nonneg (hm.removal g).1.le (hz_1_nn r hr.1 g)
  have hz_5_nn : ∀ t ≥ 0, ∀ g, 0 ≤ z t g 5 := fun t ht g => by
    rw [hz_coord_eq t ht g 5]
    dsimp only [modelInitState, modelClampedRhs]
    rw [zero_add]
    exact intervalIntegral.integral_nonneg ht fun r hr =>
      mul_nonneg ((hm.removal g).1.le.trans (hm.removal g).2) (hz_4_nn r hr.1 g)
  -- Construct `x` and prove its S-equation via the integral product rule
  let x : ℝ → ι → Mass := fun t g =>
    { s := (m.size g - doses (u g) (max t 0)) * z t g 0
      i := z t g 1
      r := z t g 2
      sv := z t g 3
      iv := z t g 4
      rv := z t g 5 }
  have hS_prod_eq : ∀ g, ∀ t ≥ 0,
      IntervalIntegrable (fun s => -foiUc m (z s) g * (x s g).s - u g s * z s g 0) volume 0 t ∧
      (x t g).s = m.initialS g +
        ∫ s in (0 : ℝ)..t, (-foiUc m (z s) g * (x s g).s - u g s * z s g 0) := by
    intro g t ht
    have hrem_eq : ∀ r ≥ 0,
        m.size g - doses (u g) r = m.size g + ∫ s in (0 : ℝ)..r, (-u g s) := fun r _ => by
      rw [doses, intervalIntegral.integral_neg]; ring
    have hz0_eq : ∀ r ≥ 0,
        z r g 0 = m.initialS g / m.size g +
          ∫ s in (0 : ℝ)..r, modelClampedRhs m u s (z s) g 0 := fun r hr => by
      simpa [modelInitState] using hz_coord_eq r hr g 0
    have hu_neg_int : IntervalIntegrable (fun s => -u g s) volume 0 t :=
      (hu.integrable g).intervalIntegrable.neg
    have hz0_rhs_int : IntervalIntegrable (fun s => modelClampedRhs m u s (z s) g 0) volume 0 t :=
      modelClampedRhs_coord_intervalIntegrable hu ht (hz_cont t ht) g 0
    have hprod := MathlibExt.Analysis.ODE.Caratheodory.add_integral_mul_add_integral
      (m.size g) (m.initialS g / m.size g) hu_neg_int hz0_rhs_int
    have hinit_prod : m.size g * (m.initialS g / m.size g) = m.initialS g := by
      by_cases hN0 : m.size g = 0
      · have hm0 : m.initialS g = 0 := by
          linarith [(hm.initial g).1, (hm.initial g).2.1, (hm.initial g).2.2]
        simp [hN0, hm0]
      · exact mul_div_cancel₀ _ hN0
    have hcongr_rhs :
        (fun s => -u g s * (m.initialS g / m.size g +
            ∫ r in (0 : ℝ)..s, modelClampedRhs m u r (z r) g 0) +
          (m.size g + ∫ r in (0 : ℝ)..s, -u g r) * modelClampedRhs m u s (z s) g 0)
        =ᶠ[ae (volume.restrict (uIoc 0 t))]
        (fun s => -foiUc m (z s) g * (x s g).s - u g s * z s g 0) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [uIoc_of_le ht] at hs
      have hs0 : 0 ≤ s := hs.1.le
      rw [← hrem_eq s hs0, ← hz0_eq s hs0]
      dsimp only [modelClampedRhs, x]
      rw [max_eq_left hs0, clampUnit_eq_self (hz_0_nn s hs0 g) (hz_0_le s hs0 g)]
      ring
    have hint_lhs : IntervalIntegrable
        (fun s => -u g s * (m.initialS g / m.size g +
            ∫ r in (0 : ℝ)..s, modelClampedRhs m u r (z r) g 0) +
          (m.size g + ∫ r in (0 : ℝ)..s, -u g r) * modelClampedRhs m u s (z s) g 0)
        volume 0 t := by
      have hz_c : ContinuousOn (fun s => m.initialS g / m.size g +
          ∫ r in (0 : ℝ)..s, modelClampedRhs m u r (z r) g 0) (uIcc 0 t) := by
        rw [uIcc_of_le ht]
        exact (hcoord_cont t ht g 0).congr fun s hs => by rw [← hz0_eq s hs.1]
      have hrem_c : ContinuousOn (fun s => m.size g + ∫ r in (0 : ℝ)..s, -u g r) (uIcc 0 t) := by
        rw [uIcc_of_le ht]
        refine ContinuousOn.congr (f := fun s => m.size g - doses (u g) s)
          (continuousOn_const.sub
            (doses_continuousOn (fun r _ => (hu.integrable g).intervalIntegrable) ht))
          fun s hs => by rw [← hrem_eq s hs.1]
      have hc0 : ContinuousOn (fun s => modelClampedRhs m u s (z s) g 0) (uIcc 0 t) := by
        rw [uIcc_of_le ht]
        have hclamp0 : ContinuousOn (fun s => clampUnit (z s g 0)) (Icc 0 t) :=
          (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn
            (hcoord_cont t ht g 0)
        have hclamp1 : ContinuousOn (fun s => clampUnit (z s g 1)) (Icc 0 t) :=
          (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn
            (hcoord_cont t ht g 1)
        have hclamp4 : ContinuousOn (fun s => clampUnit (z s g 4)) (Icc 0 t) :=
          (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn
            (hcoord_cont t ht g 4)
        have hfu : ContinuousOn (fun s => foiUc m (z s) g) (Icc 0 t) :=
          continuousOn_finsetSum _ fun j _ =>
            (continuousOn_const.mul ((continuous_const.max
              (continuous_const.min continuous_id)).comp_continuousOn (hcoord_cont t ht j 1))).add
              (continuousOn_const.mul ((continuous_const.max
                (continuous_const.min continuous_id)).comp_continuousOn (hcoord_cont t ht j 4)))
        exact (hfu.mul hclamp0).neg
      exact (hu_neg_int.mul_continuousOn hz_c).add ((hrem_c.mul hc0).intervalIntegrable)
    refine ⟨hint_lhs.congr_ae hcongr_rhs, ?_⟩
    have hS_lhs : (x t g).s = (m.size g + ∫ s in (0 : ℝ)..t, -u g s) *
        (m.initialS g / m.size g + ∫ s in (0 : ℝ)..t, modelClampedRhs m u s (z s) g 0) := by
      dsimp only [x]
      rw [max_eq_left ht, hrem_eq t ht, hz0_eq t ht]
    rw [hS_lhs, hprod, hinit_prod,
      intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hcongr_rhs)]
  -- Prove total mass equals `m.size g ≤ 1`, so all 6 coordinates lie in `[0, 1]`
  have hmass_tot : ∀ t ≥ 0, ∀ g,
      (x t g).s + (x t g).i + (x t g).r + (x t g).sv + (x t g).iv + (x t g).rv = m.size g := by
    intro t ht g
    have hs := hS_prod_eq g t ht
    have hi := modelClampedRhs_coord_intervalIntegrable hu ht (hz_cont t ht) g 1
    have hr := modelClampedRhs_coord_intervalIntegrable hu ht (hz_cont t ht) g 2
    have hsv := modelClampedRhs_coord_intervalIntegrable hu ht (hz_cont t ht) g 3
    have hiv := modelClampedRhs_coord_intervalIntegrable hu ht (hz_cont t ht) g 4
    have hrv := modelClampedRhs_coord_intervalIntegrable hu ht (hz_cont t ht) g 5
    have hsum_int :
        (∫ s in (0 : ℝ)..t, (-foiUc m (z s) g * (x s g).s - u g s * z s g 0)) +
        (∫ s in (0 : ℝ)..t, modelClampedRhs m u s (z s) g 1) +
        (∫ s in (0 : ℝ)..t, modelClampedRhs m u s (z s) g 2) +
        (∫ s in (0 : ℝ)..t, modelClampedRhs m u s (z s) g 3) +
        (∫ s in (0 : ℝ)..t, modelClampedRhs m u s (z s) g 4) +
        (∫ s in (0 : ℝ)..t, modelClampedRhs m u s (z s) g 5) = 0 := by
      rw [← intervalIntegral.integral_add hs.1 hi,
        ← intervalIntegral.integral_add (hs.1.add hi) hr,
        ← intervalIntegral.integral_add ((hs.1.add hi).add hr) hsv,
        ← intervalIntegral.integral_add (((hs.1.add hi).add hr).add hsv) hiv,
        ← intervalIntegral.integral_add ((((hs.1.add hi).add hr).add hsv).add hiv) hrv]
      have hzero : (∫ s in (0 : ℝ)..t,
          ((-foiUc m (z s) g * (x s g).s - u g s * z s g 0) +
            modelClampedRhs m u s (z s) g 1 + modelClampedRhs m u s (z s) g 2 +
            modelClampedRhs m u s (z s) g 3 + modelClampedRhs m u s (z s) g 4 +
            modelClampedRhs m u s (z s) g 5)) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs_mem => ?_
        rw [uIcc_of_le ht] at hs_mem
        dsimp only [modelClampedRhs, x]
        rw [max_eq_left hs_mem.1, clampUnit_eq_self (hz_0_nn s hs_mem.1 g) (hz_0_le s hs_mem.1 g)]
        ring
      rw [hzero, intervalIntegral.integral_zero]
    have h1 := hz_coord_eq t ht g 1
    have h2 := hz_coord_eq t ht g 2
    have h3 := hz_coord_eq t ht g 3
    have h4 := hz_coord_eq t ht g 4
    have h5 := hz_coord_eq t ht g 5
    dsimp only [modelInitState] at h1 h2 h3 h4 h5
    have hinit := (hm.initial g).2.2
    have hseq := hs.2
    change (x t g).s + z t g 1 + z t g 2 + z t g 3 + z t g 4 + z t g 5 = m.size g
    linarith
  have hx_nn : ∀ g t, 0 ≤ t → (x t g).Nonnegative := fun g t ht => by
    have hrem : 0 ≤ m.size g - doses (u g) (max t 0) :=
      sub_nonneg.mpr (hu.groupCap g (max t 0) (le_max_right _ _))
    exact ⟨mul_nonneg hrem (hz_0_nn t ht g), hz_1_nn t ht g, hz_2_nn t ht g,
      hz_3_nn t ht g, hz_4_nn t ht g, hz_5_nn t ht g⟩
  have hclamp_drop : ∀ t ≥ 0, ∀ g,
      clampUnit (z t g 0) = z t g 0 ∧ clampUnit (z t g 1) = z t g 1 ∧
      clampUnit (z t g 3) = z t g 3 ∧ clampUnit (z t g 4) = z t g 4 := by
    intro t ht g
    have hnn := hx_nn g t ht
    have htot := hmass_tot t ht g
    have hsz := model_size_le_one hm g
    refine ⟨clampUnit_eq_self (hz_0_nn t ht g) (hz_0_le t ht g), ?_, ?_, ?_⟩
    · exact clampUnit_eq_self hnn.2.1 (by linarith [hnn.1, hnn.2.2.1, hnn.2.2.2.1,
        hnn.2.2.2.2.1, hnn.2.2.2.2.2])
    · exact clampUnit_eq_self hnn.2.2.2.1 (by linarith [hnn.1, hnn.2.1, hnn.2.2.1,
        hnn.2.2.2.2.1, hnn.2.2.2.2.2])
    · exact clampUnit_eq_self hnn.2.2.2.2.1 (by linarith [hnn.1, hnn.2.1, hnn.2.2.1,
        hnn.2.2.2.1, hnn.2.2.2.2.2])
  have hfoi_eq : ∀ s ≥ 0, ∀ g, foiUc m (z s) g = foiU m x g s ∧ foiVc m (z s) g = foiV m x g s :=
    fun s hs g => by
      constructor <;> refine Finset.sum_congr rfl fun j _ => ?_
      · rw [(hclamp_drop s hs j).2.1, (hclamp_drop s hs j).2.2.2]
      · rw [(hclamp_drop s hs j).2.1, (hclamp_drop s hs j).2.2.2]
  have hflow_ae : ∀ g, ∀ T ≥ 0, ∀ᵐ s ∂volume.restrict (uIoc 0 T),
      u g s * z s g 0 = susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s) := by
    intro g T hT
    rw [uIoc_of_le hT]
    have hW_bal := doses_balance fun r _ => (hu.integrable g).intervalIntegrable
    by_cases hWT : doses (u g) T < m.size g
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hmono := doses_mono (fun r _ => (hu.integrable g).intervalIntegrable)
        (hu.nonneg g) hs.1.le hT hs.2
      have hne : m.size g - doses (u g) s ≠ 0 := (sub_pos.mpr (lt_of_le_of_lt hmono hWT)).ne'
      dsimp only [susceptibleDoses, x]
      rw [max_eq_left hs.1.le]
      field_simp [hne]
    · have hWTeq : doses (u g) T = m.size g :=
        le_antisymm (hu.groupCap g T hT) (not_lt.mp hWT)
      let D : Set ℝ := {s ∈ Icc 0 T | doses (u g) s = m.size g}
      have hW_cont : ContinuousOn (doses (u g)) (Icc 0 T) :=
        doses_continuousOn (fun r _ => (hu.integrable g).intervalIntegrable) hT
      have hD_comp : IsCompact D :=
        isCompact_Icc.of_isClosed_subset
          (isClosed_Icc.isClosed_eq hW_cont continuousOn_const) (fun _ h => h.1)
      obtain ⟨tStar, htStar_mem, htStar_min⟩ :=
        hD_comp.exists_isLeast ⟨T, ⟨⟨hT, le_rfl⟩, hWTeq⟩⟩
      have hu_zero_after : ∀ᵐ s ∂volume.restrict (Icc tStar T), u g s = 0 := by
        have hint : IntegrableOn (u g) (Icc tStar T) volume := (hu.integrable g).integrableOn
        have hzero_int : ∫ s in Icc tStar T, u g s = 0 := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le htStar_mem.1.2]
          have hsub := balance_sub htStar_mem.1.1 hT hW_bal
          rw [hWTeq, htStar_mem.2, sub_self] at hsub
          exact hsub.symm
        exact (integral_eq_zero_iff_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Icc fun s hs =>
            hu.nonneg g s (htStar_mem.1.1.trans hs.1)) hint).mp hzero_int
      have hae_after : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
          s ∈ Icc tStar T → u g s = 0 := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        rw [ae_restrict_iff' measurableSet_Icc] at hu_zero_after
        filter_upwards [hu_zero_after] with s hs _ hs2
        exact hs hs2
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_after] with s hs hafter
      by_cases hlt : s < tStar
      · have hlt_sz : doses (u g) s < m.size g :=
          lt_of_le_of_ne (hu.groupCap g s hs.1.le) fun heq => by
            linarith [htStar_min ⟨⟨hs.1.le, hs.2⟩, heq⟩]
        have hne : m.size g - doses (u g) s ≠ 0 := (sub_pos.mpr hlt_sz).ne'
        dsimp only [susceptibleDoses, x]
        rw [max_eq_left hs.1.le]
        field_simp [hne]
      · have hu0 : u g s = 0 := hafter ⟨not_lt.mp hlt, hs.2⟩
        simp [susceptibleDoses, hu0]
  refine ⟨x, fun g => ⟨fun t ht => hx_nn g t ht, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht
    have hs := hS_prod_eq g t ht
    have hae : (fun s => -foiUc m (z s) g * (x s g).s - u g s * z s g 0)
        =ᶠ[ae (volume.restrict (uIoc 0 t))]
        (fun s => -((∑ j, (m.betaUU g j * (x s j).i + m.betaUV g j * (x s j).iv)) * (x s g).s) -
          susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s)) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc, hflow_ae g t ht] with s hs_mem hfl
      rw [uIoc_of_le ht] at hs_mem
      have hfu : foiUc m (z s) g = foiU m x g s := (hfoi_eq s hs_mem.1.le g).1
      rw [hfu, hfl]
      dsimp only [foiU]
      ring
    refine ⟨hs.1.congr_ae hae, ?_⟩
    dsimp only
    rw [hs.2, intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae)]
  · intro t ht
    have h1 := modelClampedRhs_coord_intervalIntegrable hu ht (hz_cont t ht) g 1
    have hcongr : (fun s => modelClampedRhs m u s (z s) g 1)
        =ᶠ[ae (volume.restrict (uIoc 0 t))]
        (fun s => (∑ j, (m.betaUU g j * (x s j).i + m.betaUV g j * (x s j).iv)) * (x s g).s -
          m.muU g * (x s g).i) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs_mem
      rw [uIoc_of_le ht] at hs_mem
      have hs0 := hs_mem.1.le
      dsimp only [modelClampedRhs, x]
      rw [max_eq_left hs0, (hclamp_drop s hs0 g).1, (hfoi_eq s hs0 g).1]
      rfl
    refine ⟨h1.congr_ae hcongr, ?_⟩
    have heq := hz_coord_eq t ht g 1
    dsimp only [modelInitState] at heq
    change z t g 1 = m.initialI g + _
    rw [heq, intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hcongr)]
  · intro t ht
    have h2 := modelClampedRhs_coord_intervalIntegrable hu ht (hz_cont t ht) g 2
    exact ⟨h2, by simpa [modelInitState, modelClampedRhs, x] using hz_coord_eq t ht g 2⟩
  · intro t ht
    have h3 := modelClampedRhs_coord_intervalIntegrable hu ht (hz_cont t ht) g 3
    have hcongr : (fun s => modelClampedRhs m u s (z s) g 3)
        =ᶠ[ae (volume.restrict (uIoc 0 t))]
        (fun s => -((∑ j, (m.betaVU g j * (x s j).i + m.betaVV g j * (x s j).iv)) * (x s g).sv) +
          susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s)) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc, hflow_ae g t ht] with s hs_mem hfl
      rw [uIoc_of_le ht] at hs_mem
      have hs0 := hs_mem.1.le
      dsimp only [modelClampedRhs]
      rw [max_eq_left hs0, (hclamp_drop s hs0 g).1, (hclamp_drop s hs0 g).2.2.1,
        (hfoi_eq s hs0 g).2, hfl]
      change -(foiV m x g s * (x s g).sv) +
          susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s) =
        -((∑ j, (m.betaVU g j * (x s j).i + m.betaVV g j * (x s j).iv)) * (x s g).sv) +
          susceptibleDoses (u g s) (x s g).s (m.size g - doses (u g) s)
      dsimp only [foiV]
    refine ⟨h3.congr_ae hcongr, ?_⟩
    have heq := hz_coord_eq t ht g 3
    dsimp only [modelInitState] at heq
    change z t g 3 = 0 + _
    rw [heq, intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hcongr)]
  · intro t ht
    have h4 := modelClampedRhs_coord_intervalIntegrable hu ht (hz_cont t ht) g 4
    have hcongr : (fun s => modelClampedRhs m u s (z s) g 4)
        =ᶠ[ae (volume.restrict (uIoc 0 t))]
        (fun s => (∑ j, (m.betaVU g j * (x s j).i + m.betaVV g j * (x s j).iv)) * (x s g).sv -
          m.muV g * (x s g).iv) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs_mem
      rw [uIoc_of_le ht] at hs_mem
      have hs0 := hs_mem.1.le
      dsimp only [modelClampedRhs]
      rw [(hclamp_drop s hs0 g).2.2.1, (hfoi_eq s hs0 g).2]
      rfl
    refine ⟨h4.congr_ae hcongr, ?_⟩
    have heq := hz_coord_eq t ht g 4
    dsimp only [modelInitState] at heq
    change z t g 4 = 0 + _
    rw [heq, intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hcongr)]
  · intro t ht
    have h5 := modelClampedRhs_coord_intervalIntegrable hu ht (hz_cont t ht) g 5
    exact ⟨h5, by simpa [modelInitState, modelClampedRhs, x] using hz_coord_eq t ht g 5⟩

end Existence

/-! ### Section 4: Optimality of maximal-effort and stopped-effort policies -/

section Optimality

private lemma effort_nonneg {A B χ : ℝ → ℝ} (hχ : Effort A B χ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ χ t := by
  rw [hχ.rule t ht]
  split
  · exact hχ.capacity_nonneg t ht
  · exact le_min (hχ.capacity_nonneg t ht) hχ.supply_mono.derivWithin_nonneg

private lemma effort_doses_continuousOn {A B χ : ℝ → ℝ} (hχ : Effort A B χ)
    {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (doses χ) (Icc 0 t) := by
  change ContinuousOn (fun b => ∫ x in (0 : ℝ)..b, χ x) (Icc 0 t)
  simpa only [uIcc_of_le ht] using
    intervalIntegral.continuousOn_primitive_interval' (hχ.localIntegral t ht) left_mem_uIcc

private lemma effort_doses_mono {A B χ : ℝ → ℝ} (hχ : Effort A B χ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : doses χ s ≤ doses χ t := by
  have hint : IntervalIntegrable χ volume s t := (hχ.localIntegral t (hs.trans hst)).mono_set (by
    rw [uIcc_of_le hst, uIcc_of_le (hs.trans hst)]
    exact Icc_subset_Icc hs le_rfl)
  have hnn : 0 ≤ ∫ r in s..t, χ r :=
    intervalIntegral.integral_nonneg hst fun r hr => effort_nonneg hχ (hs.trans hr.1)
  unfold doses
  rw [← intervalIntegral.integral_add_adjacent_intervals (hχ.localIntegral s hs) hint]
  exact le_add_of_nonneg_right hnn

private lemma effort_doses_le_supply {A B χ : ℝ → ℝ} (hχ : Effort A B χ)
    {t : ℝ} (ht : 0 ≤ t) : doses χ t ≤ B t := by
  by_contra hgt
  push Not at hgt
  let D : Set ℝ := {r ∈ Icc 0 t | doses χ r ≤ B r}
  have hD_comp : IsCompact D := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le (effort_doses_continuousOn hχ ht)
      (hχ.supply_diff.continuousOn.mono fun _ hr => hr.1))
    (fun _ hr => hr.1)
  have h0_mem : (0 : ℝ) ∈ D := ⟨⟨le_rfl, ht⟩, by simpa [doses] using hχ.supply_nonneg 0 le_rfl⟩
  obtain ⟨s, hs_mem, hs_max⟩ := hD_comp.exists_isGreatest ⟨0, h0_mem⟩
  have hst : s < t := lt_of_le_of_ne hs_mem.1.2 fun heq => by
    rw [heq] at hs_mem
    linarith [hs_mem.2]
  have hχ_st : IntervalIntegrable χ volume s t :=
    (hχ.localIntegral t ht).mono_set (by
      rw [uIcc_of_le hst.le, uIcc_of_le ht]
      exact Icc_subset_Icc hs_mem.1.1 le_rfl)
  have hB_mono : MonotoneOn B (uIcc s t) :=
    hχ.supply_mono.mono (by
      rw [uIcc_of_le hst.le]
      exact fun _ hr => hs_mem.1.1.trans hr.1)
  have hBd_st : IntervalIntegrable (deriv B) volume s t := hB_mono.intervalIntegrable_deriv
  have h_le_deriv : ∫ r in s..t, χ r ≤ ∫ r in s..t, deriv B r := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hst.le hχ_st hBd_st fun r hr => ?_
    have hr0 : 0 < r := lt_of_le_of_lt hs_mem.1.1 hr.1
    have hrt : r ≤ t := hr.2.le
    have hBr_lt : B r < doses χ r := not_le.mp fun hrle =>
      hr.1.not_ge (hs_max ⟨⟨hr0.le, hrt⟩, hrle⟩)
    rw [hχ.rule r hr0.le, ite_eq_right (not_lt.mpr hBr_lt.le)]
    exact (min_le_right _ _).trans_eq (derivWithin_of_mem_nhds (Ici_mem_nhds hr0))
  have h_deriv_mem : ∫ r in s..t, deriv B r ∈ uIcc 0 (B t - B s) :=
    hB_mono.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.mpr (hχ.supply_mono hs_mem.1.1 ht hst.le))] at h_deriv_mem
  have h_add : doses χ t = doses χ s + ∫ r in s..t, χ r := by
    unfold doses
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hχ.localIntegral s hs_mem.1.1) hχ_st).symm
  linarith [hs_mem.2, h_deriv_mem.2]

/-- Accelerated policy construction sharing a unified time-reparameterization argument for
both Theorem 2 (`d' = m.size`) and Theorem 3 (`d' = P.finalDoses`). -/
private lemma exists_accelerated_program {m : Model ι} (hm : m.Valid) {A B χ : ℝ → ℝ}
    (hχ : Effort A B χ) {P : Program ι} (hP : Feasible m A B P) {d' : ι → ℝ}
    (hd'_ge : ∀ g, P.finalDoses g ≤ d' g) (hd'_le : ∀ g, d' g ≤ m.size g) :
    ∃ Q : Program ι,
      Feasible m A B Q ∧
      Dominates Q P ∧
      (∀ g, P.finalDoses g ≤ Q.finalDoses g ∧ Q.finalDoses g ≤ d' g) ∧
      (∀ t ≥ 0, ∑ g, doses (Q.rate g) t = min (doses χ t) (∑ g, d' g)) ∧
      (∀ t ≥ 0, ∑ g, Q.rate g t = if doses χ t < ∑ g, d' g then χ t else 0) := by
  classical
  have hne_univ : (Finset.univ : Finset ι).Nonempty :=
    Finset.nonempty_of_ne_empty fun h => by have h1 := hm.normalized; simp [h] at h1
  obtain ⟨g₀, _⟩ := hne_univ
  let T : ℝ := ∑ g, d' g
  let S_P : ℝ → ℝ := fun t => ∑ g, doses (P.rate g) t
  let S_inf : ℝ := ∑ g, P.finalDoses g
  have hP_mono : ∀ g {s t : ℝ}, 0 ≤ s → s ≤ t → doses (P.rate g) s ≤ doses (P.rate g) t :=
    fun g {s t} hs hst =>
      doses_mono (fun _ _ => (hP.integrable g).intervalIntegrable) (hP.nonneg g)
        hs (hs.trans hst) hst
  have hP_le_fin : ∀ g t, 0 ≤ t → doses (P.rate g) t ≤ P.finalDoses g := fun g t ht =>
    ge_of_tendsto (hP.limitDoses g) ((eventually_ge_atTop t).mono fun s hts => hP_mono g ht hts)
  have hfin_nn : ∀ g, 0 ≤ P.finalDoses g := fun g => by
    simpa [doses] using hP_le_fin g 0 le_rfl
  have hS_inf_nn : 0 ≤ S_inf := Finset.sum_nonneg fun g _ => hfin_nn g
  have hS_inf_le_T : S_inf ≤ T := Finset.sum_le_sum fun g _ => hd'_ge g
  have hT_nn : 0 ≤ T := hS_inf_nn.trans hS_inf_le_T
  have hT_le_one : T ≤ 1 := (Finset.sum_le_sum fun g _ => hd'_le g).trans hm.normalized.le
  have hSP_0 : S_P 0 = 0 := by simp [S_P, doses]
  have hSP_mono : MonotoneOn S_P (Ici 0) := fun s hs t _ hst =>
    Finset.sum_le_sum fun g _ => hP_mono g hs hst
  have hSP_cont : ∀ t ≥ 0, ContinuousOn S_P (Icc 0 t) := fun t ht =>
    continuousOn_finsetSum _ fun g _ =>
      doses_continuousOn (fun _ _ => (hP.integrable g).intervalIntegrable) ht
  have hSP_lim : Tendsto S_P atTop (𝓝 S_inf) :=
    tendsto_finsetSum _ fun g _ => hP.limitDoses g
  have hP_gap_le : ∀ g {s t : ℝ}, 0 ≤ s → s ≤ t →
      doses (P.rate g) t - doses (P.rate g) s ≤ S_P t - S_P s := fun g {s t} hs hst => by
    have hsum : S_P t - S_P s = ∑ j, (doses (P.rate j) t - doses (P.rate j) s) := by
      dsimp only [S_P]; rw [Finset.sum_sub_distrib]
    rw [hsum]
    exact Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hP_mono j hs hst)) (Finset.mem_univ g)
  have hP_fin_gap_le : ∀ g {t : ℝ}, 0 ≤ t →
      P.finalDoses g - doses (P.rate g) t ≤ S_inf - S_P t := fun g {t} ht => by
    have hsum : S_inf - S_P t = ∑ j, (P.finalDoses j - doses (P.rate j) t) := by
      dsimp only [S_inf, S_P]; rw [Finset.sum_sub_distrib]
    rw [hsum]
    exact Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hP_le_fin j t ht)) (Finset.mem_univ g)
  have hP_same_sum : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → S_P s = S_P t →
      ∀ g, doses (P.rate g) s = doses (P.rate g) t := fun {s t} hs hst heq g => by
    have h1 := hP_mono g hs hst
    have h2 := hP_gap_le g hs hst
    linarith
  have h_ivt : ∀ z : ℝ, 0 < z → z < S_inf → ∃ t ≥ 0, S_P t = z := fun z hz0 hzS => by
    obtain ⟨M, hM0, hMz⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and (hSP_lim.eventually (eventually_gt_nhds hzS))).exists
    obtain ⟨t, ht_mem, ht_eq⟩ :=
      intermediate_value_Icc hM0 (hSP_cont M hM0) ⟨by linarith [hSP_0], hMz.le⟩
    exact ⟨t, ht_mem.1, ht_eq⟩
  let τ : ℝ → ℝ := fun z =>
    if h : 0 < z ∧ z < S_inf then Classical.choose (h_ivt z h.1 h.2) else 0
  have hτ_spec : ∀ {z : ℝ}, 0 < z → z < S_inf → 0 ≤ τ z ∧ S_P (τ z) = z := fun {z} hz0 hzS => by
    dsimp only [τ]
    rw [dite_eq_left ⟨hz0, hzS⟩]
    exact Classical.choose_spec (h_ivt z hz0 hzS)
  let α : ι → ℝ := fun g => if T ≤ S_inf then 0 else (d' g - P.finalDoses g) / (T - S_inf)
  have hα_nn : ∀ g, 0 ≤ α g := fun g => by
    dsimp only [α]
    split_ifs with h
    · exact le_rfl
    · exact div_nonneg (sub_nonneg.mpr (hd'_ge g)) (sub_pos.mpr (not_le.mp h)).le
  have hα_sum_le : ∑ g, α g ≤ 1 := by
    by_cases hTS : T ≤ S_inf
    · simp [α, hTS]
    · have hlt : S_inf < T := not_le.mp hTS
      have hsum : ∑ g, α g = 1 := by
        dsimp only [α]
        simp only [ite_eq_right hTS]
        rw [← Finset.sum_div, Finset.sum_sub_distrib]
        exact div_self (sub_ne_zero.mpr hlt.ne')
      exact hsum.le
  have hα_le_one : ∀ g, α g ≤ 1 := fun g =>
    (Finset.single_le_sum (fun j _ => hα_nn j) (Finset.mem_univ g)).trans hα_sum_le
  let Φ : ι → ℝ → ℝ := fun g z =>
    if z ≤ 0 then 0
    else if z < S_inf then doses (P.rate g) (τ z)
    else P.finalDoses g + α g * (min z T - S_inf)
  have hΦ_0 : ∀ g, Φ g 0 = 0 := fun g => by simp [Φ]
  have hΦ_fin : ∀ g, Φ g S_inf = P.finalDoses g := fun g => by
    dsimp only [Φ]
    by_cases hS0 : S_inf ≤ 0
    · have hS0_eq : S_inf = 0 := le_antisymm hS0 hS_inf_nn
      have hg0 : P.finalDoses g = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hfin_nn j).mp hS0_eq g (Finset.mem_univ g)
      simp [hS0_eq, hg0]
    · rw [ite_eq_right hS0, ite_eq_right (lt_irrefl S_inf), min_eq_left hS_inf_le_T, sub_self,
        mul_zero, add_zero]
  have hΦ_T : ∀ g, Φ g T = d' g := fun g => by
    by_cases hTS : T ≤ S_inf
    · have hTeq : T = S_inf := le_antisymm hTS hS_inf_le_T
      have hsum0 : ∑ j, (d' j - P.finalDoses j) = 0 := by
        rw [Finset.sum_sub_distrib]; exact sub_eq_zero.mpr hTeq
      have hg_eq : d' g - P.finalDoses g = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.mpr (hd'_ge j)).mp hsum0 g
          (Finset.mem_univ g)
      rw [hTeq, hΦ_fin g]
      linarith
    · have hlt : S_inf < T := not_le.mp hTS
      have hT_pos : 0 < T := lt_of_le_of_lt hS_inf_nn hlt
      dsimp only [Φ, α]
      rw [ite_eq_right (not_le.mpr hT_pos), ite_eq_right (not_lt.mpr hlt.le), ite_eq_right hTS,
        min_eq_left le_rfl]
      have hne : T - S_inf ≠ 0 := (sub_pos.mpr hlt).ne'
      field_simp [hne]
      ring
  have hΦ_mid : ∀ g {z₁ z₂ : ℝ}, 0 ≤ z₁ → z₁ ≤ z₂ → z₂ ≤ S_inf →
      0 ≤ Φ g z₂ - Φ g z₁ ∧ Φ g z₂ - Φ g z₁ ≤ z₂ - z₁ := fun g {z₁ z₂} hz1 hz12 hz2S => by
    rcases eq_or_lt_of_le hz1 with rfl | hz1_pos
    · rcases eq_or_lt_of_le hz12 with rfl | hz2_pos
      · simp
      · rcases eq_or_lt_of_le hz2S with rfl | hz2_lt
        · rw [hΦ_0, hΦ_fin, sub_zero, sub_zero]
          refine ⟨hfin_nn g, ?_⟩
          exact Finset.single_le_sum (fun j _ => hfin_nn j) (Finset.mem_univ g)
        · have hτ := hτ_spec hz2_pos hz2_lt
          dsimp only [Φ]
          rw [ite_eq_left le_rfl, ite_eq_right (not_le.mpr hz2_pos), ite_eq_left hz2_lt, sub_zero]
          refine ⟨doses_nonneg (fun t ht => hP.nonneg g t ht) hτ.1, ?_⟩
          calc
            doses (P.rate g) (τ z₂) ≤ S_P (τ z₂) :=
              Finset.single_le_sum (fun j _ => doses_nonneg (fun t ht => hP.nonneg j t ht) hτ.1)
                (Finset.mem_univ g)
            _ = z₂ - 0 := by rw [hτ.2, sub_zero]
    · rcases eq_or_lt_of_le hz2S with rfl | hz2_lt
      · rcases eq_or_lt_of_le hz12 with rfl | hz1_lt
        · simp
        · have hτ := hτ_spec hz1_pos hz1_lt
          dsimp only [Φ]
          rw [ite_eq_right (not_le.mpr hz1_pos), ite_eq_left hz1_lt,
            (show (if S_inf ≤ 0 then 0 else if S_inf < S_inf then doses (P.rate g) (τ S_inf)
              else P.finalDoses g + α g * (min S_inf T - S_inf)) = Φ g S_inf by rfl), hΦ_fin]
          refine ⟨sub_nonneg.mpr (hP_le_fin g _ hτ.1), ?_⟩
          simpa [hτ.2] using hP_fin_gap_le g hτ.1
      · have hz1_lt : z₁ < S_inf := lt_of_le_of_lt hz12 hz2_lt
        have hτ1 := hτ_spec hz1_pos hz1_lt
        have hτ2 := hτ_spec (lt_of_lt_of_le hz1_pos hz12) hz2_lt
        dsimp only [Φ]
        rw [ite_eq_right (not_le.mpr hz1_pos), ite_eq_left hz1_lt,
          ite_eq_right (not_le.mpr (lt_of_lt_of_le hz1_pos hz12)), ite_eq_left hz2_lt]
        rcases eq_or_lt_of_le hz12 with rfl | hlt12
        · simp
        · have hτ_lt : τ z₁ < τ z₂ := by
            by_contra hle
            push Not at hle
            have hSP := hSP_mono hτ2.1 hτ1.1 hle
            rw [hτ1.2, hτ2.2] at hSP
            linarith
          refine ⟨sub_nonneg.mpr (hP_mono g hτ1.1 hτ_lt.le), ?_⟩
          simpa [hτ1.2, hτ2.2] using hP_gap_le g hτ1.1 hτ_lt.le
  have hΦ_hi : ∀ g {z₁ z₂ : ℝ}, S_inf ≤ z₁ → z₁ ≤ z₂ →
      0 ≤ Φ g z₂ - Φ g z₁ ∧ Φ g z₂ - Φ g z₁ ≤ z₂ - z₁ := fun g {z₁ z₂} hS1 h12 => by
    have hval : ∀ z : ℝ, S_inf ≤ z → Φ g z = P.finalDoses g + α g * (min z T - S_inf) := by
      intro z hz
      by_cases hz0 : z ≤ 0
      · have hz_eq : z = 0 := le_antisymm hz0 (hS_inf_nn.trans hz)
        have hS0_eq : S_inf = 0 := le_antisymm (hz.trans hz0) hS_inf_nn
        have hg0 : P.finalDoses g = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hfin_nn j).mp hS0_eq g (Finset.mem_univ g)
        rw [hz_eq, hΦ_0, hS0_eq, hg0, min_eq_left hT_nn, sub_self, mul_zero, add_zero]
      · dsimp only [Φ]
        rw [ite_eq_right hz0, ite_eq_right (not_lt.mpr hz)]
    rw [hval z₁ hS1, hval z₂ (hS1.trans h12),
      show P.finalDoses g + α g * (min z₂ T - S_inf) - (P.finalDoses g + α g * (min z₁ T - S_inf)) =
        α g * (min z₂ T - min z₁ T) by ring]
    have hmin_nn : 0 ≤ min z₂ T - min z₁ T := sub_nonneg.mpr (min_le_min_right T h12)
    have hmin_le : min z₂ T - min z₁ T ≤ z₂ - z₁ := by
      rcases le_total z₁ T with h1 | h1 <;> rcases le_total z₂ T with h2 | h2 <;>
        simp [h1, h2] <;> linarith
    refine ⟨mul_nonneg (hα_nn g) hmin_nn, ?_⟩
    exact (mul_le_of_le_one_left hmin_nn (hα_le_one g)).trans hmin_le
  have hΦ_diff_le : ∀ (g : ι) (z₁ z₂ : ℝ), z₁ ≤ z₂ →
      0 ≤ Φ g z₂ - Φ g z₁ ∧ Φ g z₂ - Φ g z₁ ≤ z₂ - z₁ := fun g z₁ z₂ h12 => by
    have hnonneg : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        0 ≤ Φ g b - Φ g a ∧ Φ g b - Φ g a ≤ b - a := fun a b ha hab => by
      rcases le_total b S_inf with hbS | hSb
      · exact hΦ_mid g ha hab hbS
      · rcases le_total a S_inf with haS | hSa
        · have h1 := hΦ_mid g ha haS le_rfl
          have h2 := hΦ_hi g le_rfl hSb
          refine ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
        · exact hΦ_hi g hSa hab
    rcases le_total z₂ 0 with hz20 | hz2_nn
    · have hz10 : z₁ ≤ 0 := h12.trans hz20
      dsimp only [Φ]
      rw [ite_eq_left hz10, ite_eq_left hz20, sub_self]
      exact ⟨le_rfl, sub_nonneg.mpr h12⟩
    · rcases le_total z₁ 0 with hz10 | hz1_nn
      · have h1 := hnonneg 0 z₂ le_rfl hz2_nn
        rw [hΦ_0] at h1
        dsimp only [Φ]
        rw [ite_eq_left hz10]
        exact ⟨h1.1, h1.2.trans (by linarith [hz10])⟩
      · exact hnonneg z₁ z₂ hz1_nn h12
  have hΦ_mono : ∀ g, Monotone (Φ g) := fun g z₁ z₂ h12 =>
    sub_nonneg.mp (hΦ_diff_le g z₁ z₂ h12).1
  have hΦ_lip : ∀ g, LipschitzWith 1 (Φ g) := fun g =>
    LipschitzWith.of_dist_le_mul fun z₁ z₂ => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      rcases le_total z₁ z₂ with h12 | h21
      · have h := hΦ_diff_le g z₁ z₂ h12
        rw [abs_sub_comm (Φ g z₁), abs_sub_comm z₁ z₂,
          abs_of_nonneg (sub_nonneg.mpr (hΦ_mono g h12)), abs_of_nonneg (sub_nonneg.mpr h12)]
        exact h.2
      · have h := hΦ_diff_le g z₂ z₁ h21
        rw [abs_of_nonneg (sub_nonneg.mpr (hΦ_mono g h21)), abs_of_nonneg (sub_nonneg.mpr h21)]
        exact h.2
  have hΦ_sum : ∀ z ∈ Icc 0 T, ∑ g, Φ g z = z := fun z hz => by
    rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
    · simp [hΦ_0]
    · by_cases hzS : z < S_inf
      · have hτ := hτ_spec hz_pos hzS
        have heach : ∀ g, Φ g z = doses (P.rate g) (τ z) := fun g => by
          dsimp only [Φ]
          rw [ite_eq_right (not_le.mpr hz_pos), ite_eq_left hzS]
        simp_rw [heach]
        exact hτ.2
      · have hSz : S_inf ≤ z := not_lt.mp hzS
        have heach : ∀ g, Φ g z = P.finalDoses g + α g * (z - S_inf) := fun g => by
          dsimp only [Φ]
          rw [ite_eq_right (not_le.mpr hz_pos), ite_eq_right hzS, min_eq_left hz.2]
        simp_rw [heach, Finset.sum_add_distrib, ← Finset.sum_mul]
        change S_inf + (∑ g, α g) * (z - S_inf) = z
        by_cases hTS : T ≤ S_inf
        · have hz_eq : z = S_inf := le_antisymm (hz.2.trans hTS) hSz
          subst hz_eq
          ring
        · have hsum_alpha : ∑ g, α g = 1 := by
            dsimp only [α]
            simp only [ite_eq_right hTS]
            rw [← Finset.sum_div, Finset.sum_sub_distrib]
            exact div_self (sub_ne_zero.mpr (not_le.mp hTS).ne')
          rw [hsum_alpha, one_mul]
          ring
  obtain ⟨K_χ0, hK_χ0⟩ := hχ.bounded
  let K_χ : ℝ := max K_χ0 0
  have hKχ_nn : 0 ≤ K_χ := le_max_right _ _
  have hχ_bd : ∀ t ≥ 0, χ t ≤ K_χ := fun t ht =>
    (le_abs_self _).trans ((hK_χ0 t ht).trans (le_max_left _ _))
  let χ_T : ℝ → ℝ := fun s => if 0 ≤ s ∧ doses χ s < T then χ s else 0
  have hχT_nn : ∀ s, 0 ≤ χ_T s := fun s => by
    dsimp only [χ_T]
    split_ifs with h
    · exact effort_nonneg hχ h.1
    · exact le_rfl
  have hχT_bd : ∀ s, χ_T s ≤ K_χ := fun s => by
    dsimp only [χ_T]
    split_ifs with h
    · exact hχ_bd s h.1
    · exact hKχ_nn
  have hχT_le_A : ∀ t ≥ 0, χ_T t ≤ A t := fun t ht => by
    dsimp only [χ_T]
    split_ifs with h
    · exact hχ.le_capacity ht
    · exact hχ.capacity_nonneg t ht
  have hχT_int_neg : ∀ t ≤ 0, IntervalIntegrable χ_T volume 0 t ∧
      ∫ s in (0 : ℝ)..t, χ_T s = 0 := fun t ht => by
    have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by rw [ae_iff]; simp
    have hae : (fun _ : ℝ => (0 : ℝ)) =ᶠ[ae (volume.restrict (uIoc 0 t))] χ_T := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hne0] with s hs0 hs_mem
      rw [uIoc_of_ge ht] at hs_mem
      have hslt : s < 0 := lt_of_le_of_ne hs_mem.2 hs0
      dsimp only [χ_T]
      rw [ite_eq_right fun h => hslt.not_ge h.1]
    refine ⟨(intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae, ?_⟩
    rw [← intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae),
      intervalIntegral.integral_zero]
  have hχT_int_pos : ∀ t ≥ 0, IntervalIntegrable χ_T volume 0 t ∧
      doses χ_T t = min (doses χ t) T := fun t ht => by
    by_cases hlt : doses χ t < T
    · have hae : χ =ᶠ[ae (volume.restrict (uIoc 0 t))] χ_T := by
        refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs => ?_
        rw [uIoc_of_le ht] at hs
        have hmono := effort_doses_mono hχ hs.1.le hs.2
        dsimp only [χ_T]
        rw [ite_eq_left ⟨hs.1.le, lt_of_le_of_lt hmono hlt⟩]
      refine ⟨(hχ.localIntegral t ht).congr_ae hae, ?_⟩
      dsimp only [doses]
      rw [← intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae)]
      exact (min_eq_left hlt.le).symm
    · have hTt : T ≤ doses χ t := not_lt.mp hlt
      let D : Set ℝ := {s ∈ Icc 0 t | T ≤ doses χ s}
      have hD_comp : IsCompact D := isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.isClosed_le continuousOn_const (effort_doses_continuousOn hχ ht))
        (fun _ hs => hs.1)
      obtain ⟨τ, hτ_mem, hτ_min⟩ := hD_comp.exists_isLeast ⟨t, ⟨⟨ht, le_rfl⟩, hTt⟩⟩
      have hτ_eq : doses χ τ = T := by
        rcases eq_or_lt_of_le hτ_mem.1.1 with hτ0 | hτ_pos
        · have hX0 : doses χ τ = 0 := by simp [← hτ0, doses]
          linarith [hτ_mem.2]
        · let r : ℕ → ℝ := fun n => max 0 (τ - 1 / ((n : ℝ) + 1))
          have hr_mem : ∀ n : ℕ, r n ∈ Icc 0 t := fun n =>
            ⟨le_max_left _ _, max_le ht ((sub_le_self _ (by positivity)).trans hτ_mem.1.2)⟩
          have hr_lt_τ : ∀ n : ℕ, r n < τ := fun n =>
            max_lt hτ_pos (sub_lt_self _ (by positivity))
          have hr_doses_lt : ∀ n : ℕ, doses χ (r n) < T := fun n => by
            by_contra hle
            exact (hr_lt_τ n).not_ge (hτ_min ⟨hr_mem n, not_lt.mp hle⟩)
          have hr_tend : Tendsto r atTop (𝓝 τ) := by
            have hsub : Tendsto (fun n : ℕ => τ - 1 / ((n : ℝ) + 1)) atTop (𝓝 (τ - 0)) :=
              tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
            have hmax : Tendsto r atTop (𝓝 (max (0 : ℝ) (τ - 0))) :=
              tendsto_const_nhds.max hsub
            rwa [sub_zero, max_eq_right hτ_pos.le] at hmax
          have hd_tend : Tendsto (fun n : ℕ => doses χ (r n)) atTop (𝓝 (doses χ τ)) :=
            ((effort_doses_continuousOn hχ ht).continuousWithinAt hτ_mem.1).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_tend
                (Eventually.of_forall hr_mem))
          exact le_antisymm
            (le_of_tendsto hd_tend (Eventually.of_forall fun n => (hr_doses_lt n).le))
            hτ_mem.2
      have hne_τ : ∀ᵐ s : ℝ, s ≠ τ := by rw [ae_iff]; simp
      have hae1 : χ =ᶠ[ae (volume.restrict (uIoc 0 τ))] χ_T := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [hne_τ] with s hs_ne hs_mem
        rw [uIoc_of_le hτ_mem.1.1] at hs_mem
        have hs_lt : s < τ := lt_of_le_of_ne hs_mem.2 hs_ne
        have hs_doses_lt : doses χ s < T :=
          not_le.mp fun hle => hs_lt.not_ge
            (hτ_min ⟨⟨hs_mem.1.le, hs_lt.le.trans hτ_mem.1.2⟩, hle⟩)
        dsimp only [χ_T]
        rw [ite_eq_left ⟨hs_mem.1.le, hs_doses_lt⟩]
      have hae2 : (fun _ : ℝ => (0 : ℝ)) =ᶠ[ae (volume.restrict (uIoc τ t))] χ_T := by
        refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs => ?_
        rw [uIoc_of_le hτ_mem.1.2] at hs
        have hT_le : T ≤ doses χ s :=
          hτ_eq ▸ effort_doses_mono hχ hτ_mem.1.1 hs.1.le
        dsimp only [χ_T]
        rw [ite_eq_right fun h => hT_le.not_gt h.2]
      have hint1 : IntervalIntegrable χ_T volume 0 τ :=
        (hχ.localIntegral τ hτ_mem.1.1).congr_ae hae1
      have hint2 : IntervalIntegrable χ_T volume τ t :=
        (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae2
      refine ⟨hint1.trans hint2, ?_⟩
      dsimp only [doses]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
        ← intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae1),
        ← intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae2),
        intervalIntegral.integral_zero, add_zero]
      exact hτ_eq.trans (min_eq_right hTt).symm
  have htend_neg : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_atBot.mpr fun b => Filter.eventually_atTop.mpr ⟨⌈-b⌉₊, fun n hn => by
      have h : (-b : ℝ) ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
      linarith⟩
  have hχT_int : Integrable χ_T volume := by
    refine integrable_of_intervalIntegral_norm_bounded (I := (1 : ℝ))
      (a := fun n : ℕ => -(n : ℝ)) (b := fun n : ℕ => (n : ℝ)) (fun n => ?_)
      htend_neg tendsto_natCast_atTop_atTop
      (Eventually.of_forall fun n => ?_)
    · have h1 := (hχT_int_neg (-(n : ℝ)) (by simp)).1.symm
      have h2 := (hχT_int_pos (n : ℝ) (Nat.cast_nonneg n)).1
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp (h1.trans h2)
    · have h1 := (hχT_int_neg (-(n : ℝ)) (by simp)).1.symm
      have h2 := (hχT_int_pos (n : ℝ) (Nat.cast_nonneg n)).1
      have hcongr : ∫ s in (-(n : ℝ))..(n : ℝ), ‖χ_T s‖ = ∫ s in (-(n : ℝ))..(n : ℝ), χ_T s :=
        intervalIntegral.integral_congr fun s _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hχT_nn s)]
      rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
        intervalIntegral.integral_symm 0 (-(n : ℝ)),
        (hχT_int_neg (-(n : ℝ)) (by simp)).2, neg_zero, zero_add]
      exact ((hχT_int_pos (n : ℝ) (Nat.cast_nonneg n)).2 ▸ min_le_right _ _).trans hT_le_one
  let W_T : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, χ_T s
  let V : ι → ℝ → ℝ := fun g t => Φ g (W_T t)
  have hWT_eq : ∀ t : ℝ, W_T t = if t ≤ 0 then 0 else min (doses χ t) T := fun t => by
    dsimp only [W_T]
    split_ifs with ht
    · exact (hχT_int_neg t ht).2
    · exact (hχT_int_pos t (not_le.mp ht).le).2
  have hWT_mem : ∀ t : ℝ, W_T t ∈ Icc 0 T := fun t => by
    rw [hWT_eq t]
    split_ifs with ht
    · exact ⟨le_rfl, hT_nn⟩
    · exact ⟨le_min (doses_nonneg (fun s hs => effort_nonneg hχ hs) (not_le.mp ht).le) hT_nn,
        min_le_right _ _⟩
  have hWT_mono : Monotone W_T := fun s t hst => by
    have h1 := hχT_int.intervalIntegrable (a := 0) (b := s)
    have h2 := hχT_int.intervalIntegrable (a := s) (b := t)
    dsimp only [W_T]
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hst fun r _ => hχT_nn r)
  have hV_mono : ∀ g, Monotone (V g) := fun g => (hΦ_mono g).comp hWT_mono
  have hV_0 : ∀ g, V g 0 = 0 := fun g => by
    dsimp only [V, W_T]; rw [intervalIntegral.integral_same, hΦ_0]
  have hV_ac : ∀ g (b : ℝ), AbsolutelyContinuousOnInterval (V g) 0 b := fun g b =>
    (hΦ_lip g).comp_absolutelyContinuousOnInterval
      (hχT_int.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hsum_V : ∀ t : ℝ, ∑ g, V g t = W_T t := fun t => hΦ_sum (W_T t) (hWT_mem t)
  let q : ι → ℝ → ℝ := fun g t =>
    if t < 0 then 0
    else if (∀ j, 0 ≤ deriv (V j) t) ∧ ∑ j, deriv (V j) t = χ_T t then deriv (V g) t
    else if g = g₀ then χ_T t else 0
  have hq_nn : ∀ g t, 0 ≤ q g t := fun g t => by
    dsimp only [q]
    split_ifs with h1 h2 h3
    · exact le_rfl
    · exact h2.1 g
    · exact hχT_nn t
    · exact le_rfl
  have hq_bd : ∀ g t, |q g t| ≤ K_χ := fun g t => by
    rw [abs_of_nonneg (hq_nn g t)]
    dsimp only [q]
    split_ifs with h1 h2 h3
    · exact hKχ_nn
    · have hle_sum : deriv (V g) t ≤ ∑ j, deriv (V j) t :=
        Finset.single_le_sum (fun j _ => h2.1 j) (Finset.mem_univ g)
      rw [h2.2] at hle_sum
      exact hle_sum.trans (hχT_bd t)
    · exact hχT_bd t
    · exact hKχ_nn
  have hq_sum : ∀ t ≥ 0, ∑ g, q g t = if doses χ t < T then χ t else 0 := fun t ht => by
    have hnot : ¬ t < 0 := not_lt.mpr ht
    have heach : ∑ g, q g t = χ_T t := by
      dsimp only [q]
      simp only [ite_eq_right hnot]
      split_ifs with h
      · exact h.2
      · rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    rw [heach]
    dsimp only [χ_T]
    rw [if_congr (and_iff_right ht) rfl rfl]
  have hq_ae_deriv : ∀ (N : ℕ) (g : ι),
      (fun t => deriv (V g) t) =ᶠ[ae (volume.restrict (uIoc 0 (N : ℝ)))] q g := by
    intro N g
    have hWT_diff := LocallyIntegrable.ae_hasDerivAt_integral hχT_int.locallyIntegrable
    have hV_diff : ∀ᵐ t : ℝ, ∀ j : ι, t ∈ uIcc 0 (N : ℝ) → DifferentiableAt ℝ (V j) t :=
      ae_all_iff.mpr fun j => (hV_ac j N).ae_differentiableAt
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hWT_diff, hV_diff] with t ht_WT ht_V ht_mem
    rw [uIoc_of_le (Nat.cast_nonneg N)] at ht_mem
    have ht_uIcc : t ∈ uIcc 0 (N : ℝ) := by
      rw [uIcc_of_le (Nat.cast_nonneg N)]; exact ⟨ht_mem.1.le, ht_mem.2⟩
    have hsum_deriv : HasDerivAt W_T (∑ j, deriv (V j) t) t := by
      have hs := HasDerivAt.fun_sum (u := Finset.univ)
        (fun j _ => (ht_V j ht_uIcc).hasDerivAt)
      rwa [show (fun y => ∑ j, V j y) = W_T from funext hsum_V] at hs
    have heq_sum : ∑ j, deriv (V j) t = χ_T t := hsum_deriv.unique (ht_WT 0)
    have hnn_deriv : ∀ j, 0 ≤ deriv (V j) t := fun j => (hV_mono j).deriv_nonneg
    dsimp only [q]
    rw [ite_eq_right (not_lt.mpr ht_mem.1.le), ite_eq_left ⟨hnn_deriv, heq_sum⟩]
  have hq_int_Icc : ∀ g {t : ℝ}, 0 ≤ t →
      IntervalIntegrable (q g) volume 0 t ∧ doses (q g) t = V g t := fun g {t} ht => by
    let N : ℕ := ⌈t⌉₊
    have htN : t ≤ (N : ℝ) := Nat.le_ceil t
    have hI : IntervalIntegrable (q g) volume 0 (N : ℝ) :=
      (hV_ac g N).intervalIntegrable_deriv.congr_ae (hq_ae_deriv N g)
    have hIt : IntervalIntegrable (q g) volume 0 t := hI.mono_set (by
      rw [uIcc_of_le ht, uIcc_of_le (Nat.cast_nonneg N)]; exact Icc_subset_Icc le_rfl htN)
    refine ⟨hIt, ?_⟩
    have hae_t : (fun s => deriv (V g) s) =ᶠ[ae (volume.restrict (uIoc 0 t))] q g := by
      have hs_sub : uIoc 0 t ⊆ uIoc 0 (N : ℝ) := by
        rw [uIoc_of_le ht, uIoc_of_le (Nat.cast_nonneg N)]
        exact Ioc_subset_Ioc_right htN
      exact ae_restrict_of_ae_restrict_of_subset hs_sub (hq_ae_deriv N g)
    dsimp only [doses]
    rw [← intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae_t),
      (hV_ac g t).integral_deriv_eq_sub, hV_0, sub_zero]
  have hq_int_neg : ∀ (g : ι) (n : ℕ), IntervalIntegrable (q g) volume (-(n : ℝ)) 0 ∧
      ∫ s in (-(n : ℝ))..0, q g s = 0 := fun g n => by
    have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by rw [ae_iff]; simp
    have hae0 : (fun _ : ℝ => (0 : ℝ)) =ᶠ[ae (volume.restrict (uIoc (-(n : ℝ)) 0))] q g := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hne0] with s hs0 hs_mem
      rw [uIoc_of_le (by linarith : (-(n : ℝ) ≤ 0))] at hs_mem
      have hslt : s < 0 := lt_of_le_of_ne hs_mem.2 hs0
      dsimp only [q]
      rw [ite_eq_left hslt]
    refine ⟨(intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae0, ?_⟩
    rw [← intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae0),
      intervalIntegral.integral_zero]
  have hq_int : ∀ g, Integrable (q g) volume := fun g => by
    refine integrable_of_intervalIntegral_norm_bounded (I := (1 : ℝ))
      (a := fun n : ℕ => -(n : ℝ)) (b := fun n : ℕ => (n : ℝ)) (fun n => ?_)
      htend_neg tendsto_natCast_atTop_atTop
      (Eventually.of_forall fun n => ?_)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        ((hq_int_neg g n).1.trans (hq_int_Icc g (Nat.cast_nonneg n)).1)
    · have hcongr : ∫ s in (-(n : ℝ))..(n : ℝ), ‖q g s‖ = ∫ s in (-(n : ℝ))..(n : ℝ), q g s :=
        intervalIntegral.integral_congr fun s _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hq_nn g s)]
      rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals (hq_int_neg g n).1
        (hq_int_Icc g (Nat.cast_nonneg n)).1, (hq_int_neg g n).2, zero_add]
      change doses (q g) (n : ℝ) ≤ 1
      rw [(hq_int_Icc g (Nat.cast_nonneg n)).2]
      exact ((hΦ_mono g (hWT_mem (n : ℝ)).2).trans_eq (hΦ_T g)).trans
        ((hd'_le g).trans (model_size_le_one hm g))
  have hq_doses_eq : ∀ g {t : ℝ}, 0 ≤ t →
      doses (q g) t = Φ g (min (doses χ t) T) := fun g {t} ht => by
    rw [(hq_int_Icc g ht).2]
    dsimp only [V]
    rw [hWT_eq t]
    split_ifs with ht0
    · have ht_zero : t = 0 := le_antisymm ht0 ht
      simp [ht_zero, doses, min_eq_left hT_nn]
    · rfl
  have hq_groupCap : ∀ g t, 0 ≤ t → doses (q g) t ≤ m.size g := fun g t ht => by
    rw [hq_doses_eq g ht]
    exact ((hΦ_mono g (min_le_right _ _)).trans_eq (hΦ_T g)).trans (hd'_le g)
  have hq_rateAdm : RateAdmissible m q :=
    ⟨hq_int, fun g => ⟨K_χ, fun t => hq_bd g t⟩, fun g t _ => hq_nn g t, hq_groupCap⟩
  let x := Classical.choose (exists_solves_of_rateAdmissible hm hq_rateAdm)
  have hx : m.Solves q x :=
    Classical.choose_spec (exists_solves_of_rateAdmissible hm hq_rateAdm)
  have hx_r_lim : ∀ g, ∃ L_r : ℝ, Tendsto (fun t => (x t g).r) atTop (𝓝 L_r) := fun g => by
    let f : ℝ → ℝ := fun t => (x (max t 0) g).r
    have hf_mono : Monotone f := fun s t hst => by
      have hs0 : 0 ≤ max s 0 := le_max_right _ _
      have hmax : max s 0 ≤ max t 0 := max_le_max_right 0 hst
      have hbal_s := (hx g).2.2.2.1 (max s 0) hs0
      have hbal_t := (hx g).2.2.2.1 (max t 0) (hs0.trans hmax)
      dsimp only [f]
      dsimp only at hbal_s hbal_t
      rw [hbal_s.2, hbal_t.2]
      have hst_int : IntervalIntegrable (fun τ => m.muU g * (x τ g).i) volume
          (max s 0) (max t 0) :=
        hbal_t.1.mono_set (by
          rw [uIcc_of_le hmax, uIcc_of_le (hs0.trans hmax)]; exact Icc_subset_Icc hs0 le_rfl)
      rw [zero_add, zero_add,
        ← intervalIntegral.integral_add_adjacent_intervals hbal_s.1 hst_int]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hmax fun τ hτ =>
        mul_nonneg (hm.removal g).1.le ((hx g).1 τ (hs0.trans hτ.1)).2.1)
    have hf_bdd : BddAbove (Set.range f) := ⟨m.size g, by
      rintro _ ⟨t, rfl⟩
      exact (mass_le_size hm hx g (le_max_right t 0)).2.2.1⟩
    refine ⟨⨆ t, f t, (tendsto_atTop_ciSup hf_mono hf_bdd).congr' ?_⟩
    exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht => by simp [f, max_eq_left ht]
  have hx_rv_lim : ∀ g, ∃ L_rv : ℝ, Tendsto (fun t => (x t g).rv) atTop (𝓝 L_rv) := fun g => by
    let f : ℝ → ℝ := fun t => (x (max t 0) g).rv
    have hf_mono : Monotone f := fun s t hst => by
      have hs0 : 0 ≤ max s 0 := le_max_right _ _
      have hmax : max s 0 ≤ max t 0 := max_le_max_right 0 hst
      have hbal_s := (hx g).2.2.2.2.2.2 (max s 0) hs0
      have hbal_t := (hx g).2.2.2.2.2.2 (max t 0) (hs0.trans hmax)
      dsimp only [f]
      dsimp only at hbal_s hbal_t
      rw [hbal_s.2, hbal_t.2]
      have hst_int : IntervalIntegrable (fun τ => m.muV g * (x τ g).iv) volume
          (max s 0) (max t 0) :=
        hbal_t.1.mono_set (by
          rw [uIcc_of_le hmax, uIcc_of_le (hs0.trans hmax)]; exact Icc_subset_Icc hs0 le_rfl)
      rw [zero_add, zero_add,
        ← intervalIntegral.integral_add_adjacent_intervals hbal_s.1 hst_int]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hmax fun τ hτ =>
        mul_nonneg ((hm.removal g).1.le.trans (hm.removal g).2)
          ((hx g).1 τ (hs0.trans hτ.1)).2.2.2.2.1)
    have hf_bdd : BddAbove (Set.range f) := ⟨m.size g, by
      rintro _ ⟨t, rfl⟩
      exact (mass_le_size hm hx g (le_max_right t 0)).2.2.2.2.2⟩
    refine ⟨⨆ t, f t, (tendsto_atTop_ciSup hf_mono hf_bdd).congr' ?_⟩
    exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht => by simp [f, max_eq_left ht]
  have hq_doses_lim : ∀ g, ∃ L_d : ℝ, Tendsto (doses (q g)) atTop (𝓝 L_d) := fun g => by
    let f : ℝ → ℝ := fun t => doses (q g) (max t 0)
    have hf_mono : Monotone f := fun s t hst =>
      doses_mono (fun _ _ => (hq_int g).intervalIntegrable) (fun _ _ => hq_nn g _)
        (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst)
    have hf_bdd : BddAbove (Set.range f) := ⟨m.size g, by
      rintro _ ⟨t, rfl⟩
      exact hq_groupCap g (max t 0) (le_max_right t 0)⟩
    refine ⟨⨆ t, f t, (tendsto_atTop_ciSup hf_mono hf_bdd).congr' ?_⟩
    exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht => by simp [f, max_eq_left ht]
  let Q : Program ι :=
    { rate := q
      path := x
      removed := fun g => Classical.choose (hx_r_lim g)
      removedV := fun g => Classical.choose (hx_rv_lim g)
      finalDoses := fun g => Classical.choose (hq_doses_lim g) }
  have hQ_adm : Admissible m Q :=
    { integrable := hq_int
      bounded := fun g => ⟨K_χ, fun t => hq_bd g t⟩
      nonneg := fun g t _ => hq_nn g t
      groupCap := hq_groupCap
      solves := hx
      unique := fun _ hy => solves_unique hm hq_rateAdm hy hx
      limitU := fun g => Classical.choose_spec (hx_r_lim g)
      limitV := fun g => Classical.choose_spec (hx_rv_lim g)
      limitDoses := fun g => Classical.choose_spec (hq_doses_lim g) }
  have hQ_sum_doses : ∀ t ≥ 0, ∑ g, doses (Q.rate g) t = min (doses χ t) T := fun t ht => by
    dsimp only [Q]
    simp_rw [hq_doses_eq _ ht]
    refine hΦ_sum (min (doses χ t) T) ?_
    exact ⟨le_min (doses_nonneg (fun s hs => effort_nonneg hχ hs) ht) hT_nn, min_le_right _ _⟩
  have hQ_feas : Feasible m A B Q :=
    { toAdmissible := hQ_adm
      resources :=
        { integrable := fun g _ _ => (hq_int g).intervalIntegrable
          nonneg := fun g t _ => hq_nn g t
          rate := fun t ht => by
            dsimp only [Q]
            rw [hq_sum t ht]
            split_ifs
            · exact hχ.le_capacity ht
            · exact hχ.capacity_nonneg t ht
          supply := fun t ht => by
            rw [hQ_sum_doses t ht]
            exact (min_le_left _ _).trans (effort_doses_le_supply hχ ht)
          size := hq_groupCap } }
  have hQ_dom : Dominates Q P := fun g t ht => by
    dsimp only [Q]
    rw [hq_doses_eq g ht]
    have hSP_le_z : S_P t ≤ min (doses χ t) T := by
      refine le_min ?_ ((Finset.sum_le_sum fun j _ => hP_le_fin j t ht).trans hS_inf_le_T)
      exact (hP.total_le_fullEffort hm hχ ht).trans (min_le_left _ _)
    let z : ℝ := min (doses χ t) T
    by_cases hzS : z < S_inf
    · by_cases hSP0 : S_P t = 0
      · have hg0 : doses (P.rate g) t = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
            doses_nonneg (fun s hs => hP.nonneg j s hs) ht).mp hSP0 g (Finset.mem_univ g)
        rw [hg0]
        exact (hΦ_0 g).symm.trans_le (hΦ_mono g (le_min
          (doses_nonneg (fun s hs => effort_nonneg hχ hs) ht) hT_nn))
      · have hSP_pos : 0 < S_P t :=
          lt_of_le_of_ne (Finset.sum_nonneg fun j _ =>
            doses_nonneg (fun s hs => hP.nonneg j s hs) ht) (Ne.symm hSP0)
        have hz_pos : 0 < z := lt_of_lt_of_le hSP_pos hSP_le_z
        have hτ := hτ_spec hz_pos hzS
        have hPhi_eq : Φ g z = doses (P.rate g) (τ z) := by
          dsimp only [Φ]; rw [ite_eq_right (not_le.mpr hz_pos), ite_eq_left hzS]
        rw [hPhi_eq]
        rcases le_total t (τ z) with htτ | hτt
        · exact hP_mono g ht htτ
        · have hSP_eq : S_P (τ z) = S_P t :=
            le_antisymm (hSP_mono hτ.1 ht hτt) (hτ.2.symm ▸ hSP_le_z)
          exact (hP_same_sum hτ.1 hτt hSP_eq g).symm.le
    · exact (hP_le_fin g t ht).trans
        ((hΦ_fin g).symm.trans_le (hΦ_mono g (not_lt.mp hzS)))
  have hQ_fin : ∀ g, P.finalDoses g ≤ Q.finalDoses g ∧ Q.finalDoses g ≤ d' g := fun g => by
    refine ⟨hQ_dom.finalDoses_le hP.toAdmissible hQ_adm g, ?_⟩
    exact le_of_tendsto (hQ_adm.limitDoses g) ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => by
      dsimp only [Q]
      rw [hq_doses_eq g ht]
      exact (hΦ_mono g (min_le_right _ _)).trans_eq (hΦ_T g))
  exact ⟨Q, hQ_feas, hQ_dom, hQ_fin, hQ_sum_doses, fun t ht => hq_sum t ht⟩

end Optimality

/-- Theorem 2. In a valid model of total size one, suppose a feasible
minimizer of `burden w` exists under capacity `A` and supply `B`. Assume `Effort A B χ`: on
`[0,∞)`, `A,B ≥ 0`, `B` is nondecreasing and differentiable, `χ` is bounded and locally
integrable, and, writing `X(t) = ∫₀ᵗ χ`, its rate equals `A(t)` if `X(t) < B(t)` and
`min(A(t), B′(t))` otherwise. The derivative is within the half-line.

There is a minimizer `Q` with `∑ g, ∫₀ᵗ Q.rate g = min(X(t), 1)` for every `t ≥ 0`.
If `χ` is continuous within the half-line at almost every point there, there is a minimizer
whose total rate at **every** `t ≥ 0` is `χ(t)` for `X(t) < 1` and zero for `X(t) ≥ 1`. -/
theorem exists_optimal_fullEffort (m : Model ι) (hm : m.Valid) (w : Weights ι)
    (A B χ : ℝ → ℝ) (hχ : Effort A B χ) (hmin : ∃ P, Optimal m A B (burden w) P) :
    (∃ Q, Optimal m A B (burden w) Q ∧
      ∀ t ≥ 0, ∑ g, doses (Q.rate g) t = min (doses χ t) 1) ∧
    ((∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ContinuousWithinAt χ (Ici 0) t) →
      ∃ Q, Optimal m A B (burden w) Q ∧ ∀ t ≥ 0,
        ∑ g, Q.rate g t = if doses χ t < 1 then χ t else 0) := by
  obtain ⟨P, hP⟩ := hmin
  have hP_le : ∀ g, P.finalDoses g ≤ m.size g := fun g =>
    le_of_tendsto (hP.1.limitDoses g)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hP.1.groupCap g t ht)
  obtain ⟨Q, hQ_feas, hQ_dom, _, hQ_doses, hQ_rate⟩ :=
    exists_accelerated_program hm hχ hP.1 hP_le (fun _ => le_rfl)
  rw [hm.normalized] at hQ_doses hQ_rate
  have hQ_opt : Optimal m A B (burden w) Q := by
    refine ⟨hQ_feas, isMinOn_iff.mpr fun V hV => ?_⟩
    exact (burden_le_of_dominates m hm w P Q hP.1.toAdmissible hQ_feas.toAdmissible
      hQ_dom).trans (isMinOn_iff.mp hP.2 V hV)
  exact ⟨⟨Q, hQ_opt, hQ_doses⟩, fun _ => ⟨Q, hQ_opt, hQ_rate⟩⟩

/-- Theorem 3. In a valid model with `Effort A B χ`, suppose `P`
minimizes `J(V) = burden w V + F(V.finalDoses)` over feasible programs for an arbitrary
function `F` of the terminal group-dose vector. Write `T = ∑ g, P.finalDoses g` and
`X(t) = ∫₀ᵗ χ`. There exists a minimizer `Q` of the same objective with
`Q.finalDoses = P.finalDoses` and `∑ g, ∫₀ᵗ Q.rate g = min(X(t), T)` at every `t ≥ 0`.

If `χ` is continuous within `[0,∞)` almost everywhere there, there is a minimizer with that same
terminal vector whose total rate is `χ(t)` when `X(t) < T` and zero when `X(t) ≥ T`, for every
`t ≥ 0`. This convention assigns zero at a finite switch without changing any integral; the
cumulative formula also covers a target approached only as `t → ∞` (Appendix A.6). -/
theorem exists_optimal_stoppedEffort (m : Model ι) (hm : m.Valid) (w : Weights ι)
    (F : (ι → ℝ) → ℝ) (A B χ : ℝ → ℝ) (hχ : Effort A B χ) (P : Program ι)
    (hP : Optimal m A B (fun V => burden w V + F V.finalDoses) P) :
    let target := ∑ g, P.finalDoses g
    let J := fun V => burden w V + F V.finalDoses
    (∃ Q, Optimal m A B J Q ∧ Q.finalDoses = P.finalDoses ∧
      ∀ t ≥ 0, ∑ g, doses (Q.rate g) t = min (doses χ t) target) ∧
    ((∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ContinuousWithinAt χ (Ici 0) t) →
      ∃ Q, Optimal m A B J Q ∧ Q.finalDoses = P.finalDoses ∧ ∀ t ≥ 0,
        ∑ g, Q.rate g t = if doses χ t < target then χ t else 0) := by
  have hP_le : ∀ g, P.finalDoses g ≤ m.size g := fun g =>
    le_of_tendsto (hP.1.limitDoses g)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hP.1.groupCap g t ht)
  obtain ⟨Q, hQ_feas, hQ_dom, hQ_fin, hQ_doses, hQ_rate⟩ :=
    exists_accelerated_program hm hχ hP.1 (fun _ => le_rfl) hP_le
  have hQ_eq : Q.finalDoses = P.finalDoses := funext fun g =>
    le_antisymm (hQ_fin g).2 (hQ_fin g).1
  have hQ_opt : Optimal m A B (fun V => burden w V + F V.finalDoses) Q :=
    optimal_of_same_finalDoses w F hP hQ_feas hQ_eq
      (burden_le_of_dominates m hm w P Q hP.1.toAdmissible hQ_feas.toAdmissible hQ_dom)
  exact ⟨⟨Q, hQ_opt, hQ_eq, hQ_doses⟩, fun _ => ⟨Q, hQ_opt, hQ_eq, hQ_rate⟩⟩

end WantedExt.Biology.Epidemiology.VaccinationEffortWanted
