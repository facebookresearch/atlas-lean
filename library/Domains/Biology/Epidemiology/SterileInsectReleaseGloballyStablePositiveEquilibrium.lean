/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SterileInsectRelease
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.Analysis.Control.Barbalat
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Positive-equilibrium stability for sterile insect releases

The aquatic and female populations have a nonincreasing quadratic energy. Boundedness and
Barbălat's lemma make its dissipation tend to zero, so the only possible limits are the two
equilibria. A positive weighted population excludes extinction for the initial states in the
theorem. Linear relaxation gives male convergence. A nearby solution keeps its female population
away from zero, giving exponential decay of a quadratic energy that also controls the male error.

## Main results

* `globallyStable_positiveEquilibrium`:
  global convergence for nonnegative solutions with positive initial aquatic or female population
  when the offspring number exceeds one, and a uniform local exponential estimate.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-A, Theorem 1 and Eq. (3).
-/

@[expose] public section

open Filter Topology Real Set
open scoped NNReal

namespace Domains.Biology.Epidemiology.SterileInsectReleaseGloballyStablePositiveEquilibrium

open Domains.Biology.Epidemiology.SterileInsectRelease

private noncomputable def femaleRatio (p : Params) : ℝ := p.ν * p.νE / p.δF

private noncomputable def energyWeight (p : Params) : ℝ :=
  femaleRatio p ^ 2 * p.δF / (p.νE + p.δE)

private noncomputable def energy (p : Params) (E F : ℝ) : ℝ :=
  energyWeight p * (E - (positiveEquilibrium p).1) ^ 2 +
    (F - (positiveEquilibrium p).2.2) ^ 2

private noncomputable def dissipation (p : Params) (E F : ℝ) : ℝ :=
  2 * p.δF * (F - femaleRatio p * E) ^ 2 +
    2 * energyWeight p * (p.βE / p.K) * F * (E - (positiveEquilibrium p).1) ^ 2

private lemma ratio_pos (p : Params) : 0 < femaleRatio p :=
  div_pos (mul_pos p.ν_pos p.νE_pos) p.δF_pos

private lemma weight_pos (p : Params) : 0 < energyWeight p :=
  div_pos (mul_pos (pow_pos (ratio_pos p) 2) p.δF_pos) (add_pos p.νE_pos p.δE_pos)

private lemma energy_nonneg (p : Params) (E F : ℝ) : 0 ≤ energy p E F :=
  add_nonneg (mul_nonneg (weight_pos p).le (sq_nonneg _)) (sq_nonneg _)

private lemma dissipation_nonneg (p : Params) (E F : ℝ) (hF : 0 ≤ F) :
    0 ≤ dissipation p E F := by
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.δF_pos.le) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (weight_pos p).le)
      (div_pos p.βE_pos p.K_pos).le) hF) (sq_nonneg _))

private lemma equilibrium_balance (p : Params) :
    (positiveEquilibrium p).2.2 = femaleRatio p * (positiveEquilibrium p).1 ∧
      energyWeight p * p.βE * (1 - (positiveEquilibrium p).1 / p.K) =
        p.δF * femaleRatio p ∧
      energyWeight p * (p.νE + p.δE) = p.δF * femaleRatio p ^ 2 := by
  have hb := p.βE_pos.ne'
  have hd := p.δF_pos.ne'
  have ha := (add_pos p.νE_pos p.δE_pos).ne'
  have hk := p.K_pos.ne'
  have hn := p.ν_pos.ne'
  have he := p.νE_pos.ne'
  dsimp [positiveEquilibrium, energyWeight, femaleRatio, offspringNumber]
  constructor
  · ring
  constructor
  · field_simp [hb, hd, ha, hk, hn, he]
    ring
  · field_simp [ha]

private lemma energy_deriv {p : Params} {E M F : ℝ → ℝ}
    (hs : IsSolution p E M F) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => energy p (E t) (F t))
      (-dissipation p (E t) (F t)) (Ici 0) t := by
  have hE := ((hs t ht).1.sub_const (positiveEquilibrium p).1).pow 2
  have hF := ((hs t ht).2.2.1.sub_const (positiveEquilibrium p).2.2).pow 2
  refine ((hE.const_mul (energyWeight p)).add hF).congr_deriv ?_
  obtain ⟨hFstar, hcross, hsquare⟩ := equilibrium_balance p
  dsimp [energy, dissipation, aquaticField, femaleField]
  rw [hFstar]
  have hbd : p.ν * p.νE = p.δF * femaleRatio p := by
    dsimp [femaleRatio]
    exact (mul_div_cancel₀ _ p.δF_pos.ne').symm
  rw [hbd]
  have heq : energyWeight p * p.βE -
      energyWeight p * (p.βE / p.K) * (positiveEquilibrium p).1 =
        p.δF * femaleRatio p := by
    calc
      _ = energyWeight p * p.βE * (1 - (positiveEquilibrium p).1 / p.K) := by ring
      _ = _ := hcross
  simp only [pow_one]
  linear_combination 2 * (E t - (positiveEquilibrium p).1) * F t * heq -
    2 * (E t - (positiveEquilibrium p).1) * E t * hsquare

private lemma energy_antitone {p : Params} {E M F : ℝ → ℝ}
    (hs : IsSolution p E M F) : AntitoneOn (fun t => energy p (E t) (F t)) (Ici 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht => (energy_deriv hs ht).continuousWithinAt)
    (fun t ht => (energy_deriv hs (interior_subset ht)).mono interior_subset)
  intro t ht
  exact neg_nonpos.mpr (dissipation_nonneg p _ _ (hs t (interior_subset ht)).2.2.2.2.2)

private lemma energy_limit {p : Params} {E M F : ℝ → ℝ}
    (hs : IsSolution p E M F) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun t => energy p (E t) (F t)) atTop (𝓝 L) := by
  have hanti : Antitone (fun t : ℝ => energy p (E (max t 0)) (F (max t 0))) :=
    fun s t hst => energy_antitone hs (le_max_right _ _) (le_max_right _ _)
      (max_le_max_right 0 hst)
  have hb : BddBelow (range (fun t : ℝ => energy p (E (max t 0)) (F (max t 0)))) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact energy_nonneg p _ _⟩
  let L := ⨅ t : ℝ, energy p (E (max t 0)) (F (max t 0))
  have h : Tendsto (fun t => energy p (E t) (F t)) atTop (𝓝 L) :=
    (tendsto_atTop_ciInf hanti hb).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => by simp only [max_eq_left ht])
  exact ⟨_, ge_of_tendsto h (Eventually.of_forall fun t => energy_nonneg p _ _), h⟩

private lemma population_bound {p : Params} {E M F : ℝ → ℝ}
    (hs : IsSolution p E M F) : ∃ B : ℝ, 0 < B ∧
      ∀ t, 0 ≤ t → E t ∈ Icc 0 B ∧ F t ∈ Icc 0 B := by
  let V₀ := energy p (E 0) (F 0)
  let BE := (positiveEquilibrium p).1 + V₀ / energyWeight p + 1
  let BF := (positiveEquilibrium p).2.2 + V₀ + 1
  refine ⟨max 1 (max BE BF), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro t ht
  have hV : energy p (E t) (F t) ≤ V₀ := energy_antitone hs le_rfl ht ht
  have hEsq : (E t - (positiveEquilibrium p).1) ^ 2 ≤ V₀ / energyWeight p := by
    apply (le_div_iff₀ (weight_pos p)).2
    dsimp [energy] at hV
    nlinarith [sq_nonneg (F t - (positiveEquilibrium p).2.2)]
  have hFsq : (F t - (positiveEquilibrium p).2.2) ^ 2 ≤ V₀ := by
    dsimp [energy] at hV
    nlinarith [mul_nonneg (weight_pos p).le (sq_nonneg (E t - (positiveEquilibrium p).1))]
  have hE : E t ≤ BE := by
    dsimp [BE]
    nlinarith [sq_nonneg (E t - (positiveEquilibrium p).1 - 1 / 2)]
  have hF : F t ≤ BF := by
    dsimp [BF]
    nlinarith [sq_nonneg (F t - (positiveEquilibrium p).2.2 - 1 / 2)]
  exact ⟨⟨(hs t ht).2.2.2.1, hE.trans ((le_max_left _ _).trans (le_max_right _ _))⟩,
    ⟨(hs t ht).2.2.2.2.2, hF.trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

private lemma fields_bound (p : Params) {B E F : ℝ} (hB : 0 ≤ B)
    (hE : E ∈ Icc 0 B) (hF : F ∈ Icc 0 B) :
    |aquaticField p E F| ≤ p.βE * B * (1 + B / p.K) + (p.νE + p.δE) * B ∧
      |femaleField p E F| ≤ (p.ν * p.νE + p.δF) * B := by
  have hEF : |E| ≤ B := by simpa only [abs_of_nonneg hE.1] using hE.2
  have hFF : |F| ≤ B := by simpa only [abs_of_nonneg hF.1] using hF.2
  have hf : |1 - E / p.K| ≤ 1 + B / p.K := by
    calc
      _ ≤ |(1 : ℝ)| + |E / p.K| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (1 : ℝ) 0 (E / p.K)
      _ = 1 + |E| / p.K := by rw [abs_one, abs_div, abs_of_pos p.K_pos]
      _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right hEF p.K_pos.le) _
  constructor
  · calc
      _ ≤ |p.βE * F * (1 - E / p.K)| + |(p.νE + p.δE) * E| := by
        simpa only [aquaticField, sub_zero, zero_sub, abs_neg] using
          abs_sub_le (p.βE * F * (1 - E / p.K)) 0 ((p.νE + p.δE) * E)
      _ = p.βE * |F| * |1 - E / p.K| + (p.νE + p.δE) * |E| := by
        rw [abs_mul, abs_mul, abs_of_pos p.βE_pos, abs_mul,
          abs_of_pos (add_pos p.νE_pos p.δE_pos)]
      _ ≤ _ := add_le_add (mul_le_mul
        (mul_le_mul_of_nonneg_left hFF p.βE_pos.le) hf (abs_nonneg _)
        (mul_nonneg p.βE_pos.le hB))
        (mul_le_mul_of_nonneg_left hEF (add_pos p.νE_pos p.δE_pos).le)
  · calc
      _ ≤ |p.ν * p.νE * E| + |p.δF * F| := by
        simpa only [femaleField, sub_zero, zero_sub, abs_neg] using
          abs_sub_le (p.ν * p.νE * E) 0 (p.δF * F)
      _ = p.ν * p.νE * |E| + p.δF * |F| := by
        rw [abs_mul, abs_mul, abs_of_pos p.ν_pos, abs_of_pos p.νE_pos,
          abs_mul, abs_of_pos p.δF_pos]
      _ ≤ p.ν * p.νE * B + p.δF * B := add_le_add
        (mul_le_mul_of_nonneg_left hEF (mul_pos p.ν_pos p.νE_pos).le)
        (mul_le_mul_of_nonneg_left hFF p.δF_pos.le)
      _ = _ := by ring

private lemma populations_uniformContinuous {p : Params} {E M F : ℝ → ℝ}
    (hs : IsSolution p E M F) :
    UniformContinuousOn (fun t => (E t, F t)) (Ici 0) := by
  obtain ⟨B, hB, hb⟩ := population_bound hs
  have hβ := p.βE_pos
  have hK := p.K_pos
  have hA := add_pos p.νE_pos p.δE_pos
  have hbirth := mul_pos p.ν_pos p.νE_pos
  have hd := p.δF_pos
  let CE : ℝ≥0 := ⟨p.βE * B * (1 + B / p.K) + (p.νE + p.δE) * B, by positivity⟩
  let CF : ℝ≥0 := ⟨(p.ν * p.νE + p.δF) * B, by positivity⟩
  have hE : LipschitzOnWith CE E (Ici 0) :=
    (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht => (hs t ht).1) (fun t ht => by
        change |aquaticField p (E t) (F t)| ≤ CE
        exact (fields_bound p hB.le (hb t ht).1 (hb t ht).2).1)
  have hF : LipschitzOnWith CF F (Ici 0) :=
    (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht => (hs t ht).2.2.1) (fun t ht => by
        change |femaleField p (E t) (F t)| ≤ CF
        exact (fields_bound p hB.le (hb t ht).1 (hb t ht).2).2)
  exact (hE.prodMk hF).uniformContinuousOn

private lemma dissipation_uniformContinuous {p : Params} {E M F : ℝ → ℝ}
    (hs : IsSolution p E M F) :
    UniformContinuousOn (fun t => dissipation p (E t) (F t)) (Ici 0) := by
  obtain ⟨B, _, hb⟩ := population_bound hs
  have hd : Continuous (fun x : ℝ × ℝ => dissipation p x.1 x.2) := by
    unfold dissipation
    fun_prop
  exact ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hd.continuousOn).comp
    (populations_uniformContinuous hs) (fun t ht => hb t ht)

private lemma dissipation_tendsto_zero {p : Params} {E M F : ℝ → ℝ}
    (hs : IsSolution p E M F) :
    Tendsto (fun t => dissipation p (E t) (F t)) atTop (𝓝 0) := by
  obtain ⟨L, _, hL⟩ := energy_limit hs
  have hshift : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_id
  have hV := hL.comp hshift
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun t => energy p (E (1 + t)) (F (1 + t)))
      (-dissipation p (E (1 + t)) (F (1 + t))) t := by
    intro t ht
    exact HasDerivAt.comp_const_add 1 t ((energy_deriv hs (by linarith)).hasDerivAt
      (Ici_mem_nhds (by linarith)))
  have hg : UniformContinuousOn (fun t => -dissipation p (E (1 + t)) (F (1 + t)))
      (Ici 0) := (_root_.uniformContinuous_neg.comp_uniformContinuousOn
    (dissipation_uniformContinuous hs)).comp
    (uniformContinuous_const.add uniformContinuous_id).uniformContinuousOn
    (fun t ht => by change 0 ≤ 1 + t; change 0 ≤ t at ht; linarith)
  have h := (MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_uniformContinuousOn hV hd hg).neg
  simp only [neg_neg, neg_zero] at h
  have hback : Tendsto (fun t : ℝ => t + (-1)) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_id
  exact (h.comp hback).congr fun t => by dsimp; congr 2 <;> ring

private lemma dissipation_zero {p : Params}
    {E F : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F) (hD : dissipation p E F = 0) :
    (E = 0 ∧ F = 0) ∨
      (E = (positiveEquilibrium p).1 ∧ F = (positiveEquilibrium p).2.2) := by
  have hw := weight_pos p
  have hk := div_pos p.βE_pos p.K_pos
  have hr := ratio_pos p
  have hFterm : 0 ≤ 2 * energyWeight p * (p.βE / p.K) * F *
      (E - (positiveEquilibrium p).1) ^ 2 := by positivity
  have hfirst : (F - femaleRatio p * E) ^ 2 = 0 := by
    dsimp [dissipation] at hD
    nlinarith [sq_nonneg (F - femaleRatio p * E), p.δF_pos]
  have hrel : F = femaleRatio p * E := by nlinarith [sq_nonneg (F - femaleRatio p * E)]
  have hprod : F * (E - (positiveEquilibrium p).1) ^ 2 = 0 := by
    dsimp [dissipation] at hD
    rw [hfirst] at hD
    have hcoef : 0 < 2 * energyWeight p * (p.βE / p.K) := by positivity
    nlinarith [mul_nonneg hF (sq_nonneg (E - (positiveEquilibrium p).1))]
  rcases mul_eq_zero.mp hprod with hFzero | hsquare
  · exact Or.inl ⟨by nlinarith, hFzero⟩
  · have hEstar : E = (positiveEquilibrium p).1 := by nlinarith
    exact Or.inr ⟨hEstar, by rw [hrel, hEstar, (equilibrium_balance p).1]⟩

private lemma planar_dichotomy {p : Params} (hN : 1 < offspringNumber p)
    {E M F : ℝ → ℝ} (hs : IsSolution p E M F) :
    (Tendsto E atTop (𝓝 0) ∧ Tendsto F atTop (𝓝 0)) ∨
      (Tendsto E atTop (𝓝 (positiveEquilibrium p).1) ∧
        Tendsto F atTop (𝓝 (positiveEquilibrium p).2.2)) := by
  obtain ⟨B, _, hB⟩ := population_bound hs
  obtain ⟨L, _, hL⟩ := energy_limit hs
  have hD := dissipation_tendsto_zero hs
  have hmem : ∀ᶠ t in atTop, (E t, F t) ∈ Icc 0 B ×ˢ Icc 0 B :=
    (eventually_ge_atTop 0).mono hB
  have hVc : Continuous (fun x : ℝ × ℝ => energy p x.1 x.2) := by
    unfold energy
    fun_prop
  have hDc : Continuous (fun x : ℝ × ℝ => dissipation p x.1 x.2) := by
    unfold dissipation
    fun_prop
  have hcluster : ∀ y ∈ Icc 0 B ×ˢ Icc 0 B,
      MapClusterPt y atTop (fun t => (E t, F t)) →
      energy p y.1 y.2 = L ∧ ((y.1 = 0 ∧ y.2 = 0) ∨
        (y.1 = (positiveEquilibrium p).1 ∧ y.2 = (positiveEquilibrium p).2.2)) := by
    intro y hy hyc
    have hVL : energy p y.1 y.2 = L :=
      eq_of_nhds_neBot (((hyc.continuousAt_comp hVc.continuousAt).clusterPt.mono hL).neBot)
    have hDzero : dissipation p y.1 y.2 = 0 :=
      eq_of_nhds_neBot (((hyc.continuousAt_comp hDc.continuousAt).clusterPt.mono hD).neBot)
    exact ⟨hVL, dissipation_zero hy.1.1 hy.2.1 hDzero⟩
  by_cases hzero : L = 0
  · right
    have h : Tendsto (fun t => (E t, F t)) atTop
        (𝓝 ((positiveEquilibrium p).1, (positiveEquilibrium p).2.2)) := by
      apply (isCompact_Icc.prod isCompact_Icc).tendsto_nhds_of_unique_mapClusterPt hmem
      intro y hy hyc
      obtain ⟨hVL, hz | hp⟩ := hcluster y hy hyc
      · have hq := (positiveEquilibrium_pos hN).1
        have hw := weight_pos p
        rw [hz.1, hz.2, hzero] at hVL
        dsimp [energy] at hVL
        nlinarith [sq_pos_of_pos hq, sq_nonneg ((positiveEquilibrium p).2.2)]
      · exact Prod.ext hp.1 hp.2
    exact ⟨(continuous_fst.tendsto _).comp h, (continuous_snd.tendsto _).comp h⟩
  · left
    have h : Tendsto (fun t => (E t, F t)) atTop (𝓝 ((0 : ℝ), (0 : ℝ))) := by
      apply (isCompact_Icc.prod isCompact_Icc).tendsto_nhds_of_unique_mapClusterPt hmem
      intro y hy hyc
      obtain ⟨hVL, hz | hp⟩ := hcluster y hy hyc
      · exact Prod.ext hz.1 hz.2
      · rw [hp.1, hp.2] at hVL
        simp only [energy, sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at hVL
        exact (hzero hVL.symm).elim
    exact ⟨(continuous_fst.tendsto _).comp h, (continuous_snd.tendsto _).comp h⟩

private lemma extinction_excluded {p : Params} (hN : 1 < offspringNumber p)
    {E M F : ℝ → ℝ} (hs : IsSolution p E M F) (hinit : E 0 ≠ 0 ∨ F 0 ≠ 0)
    (hE : Tendsto E atTop (𝓝 0)) (hF : Tendsto F atTop (𝓝 0)) : False := by
  let a := p.νE + p.δE
  let b := p.ν * p.νE
  let k := p.βE / p.K
  let c := (a / b + p.βE / p.δF) / 2
  have ha : 0 < a := add_pos p.νE_pos p.δE_pos
  have hb : 0 < b := mul_pos p.ν_pos p.νE_pos
  have hk : 0 < k := div_pos p.βE_pos p.K_pos
  have hNb : a * p.δF < p.βE * b := by
    have h := (lt_div_iff₀ (mul_pos ha p.δF_pos)).mp hN
    simpa only [offspringNumber, one_mul, mul_assoc] using h
  have hgap : a / b < p.βE / p.δF :=
    (div_lt_div_iff₀ hb p.δF_pos).2 hNb
  have hc : 0 < c := div_pos
    (add_pos (div_pos ha hb) (div_pos p.βE_pos p.δF_pos)) (by norm_num)
  have hcb : a < c * b := (div_lt_iff₀ hb).mp (by dsimp [c]; linarith)
  have hcd : c * p.δF < p.βE := (lt_div_iff₀ p.δF_pos).mp (by dsimp [c]; linarith)
  let η := p.βE - c * p.δF
  have hη : 0 < η := sub_pos.mpr hcd
  let S := fun t => E t + c * F t
  let S' := fun t => (c * b - a) * E t + (η - k * E t) * F t
  have hderiv : ∀ t, 0 ≤ t → HasDerivWithinAt S (S' t) (Ici 0) t := by
    intro t ht
    refine ((hs t ht).1.add ((hs t ht).2.2.1.const_mul c)).congr_deriv ?_
    dsimp [aquaticField, femaleField, S', a, b, k, η]
    ring
  have hS0 : 0 < S 0 := by
    have hE0 := (hs 0 le_rfl).2.2.2.1
    have hF0 := (hs 0 le_rfl).2.2.2.2.2
    dsimp [S]
    rcases hinit with he | hf
    · have : 0 < E 0 := lt_of_le_of_ne hE0 (Ne.symm he)
      nlinarith
    · have : 0 < F 0 := lt_of_le_of_ne hF0 (Ne.symm hf)
      nlinarith
  obtain ⟨B, hB, hbound⟩ := population_bound hs
  let A := k * B / c
  have hcancel : A * c = k * B := div_mul_cancel₀ _ hc.ne'
  have hA : 0 < A := div_pos (mul_pos hk hB) hc
  have hSpos : ∀ t, 0 ≤ t → 0 < S t := by
    intro t ht
    have h := le_exp_mul_of_hasDerivWithinAt_Ici (a := A)
      (fun t ht => (hderiv t ht).neg) (fun t ht => by
        have hnE := (hs t ht).2.2.2.1
        have hnF := (hs t ht).2.2.2.2.2
        have hEF : k * E t * F t ≤ k * B * F t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbound t ht).1.2 hk.le) hnF
        have hAE : 0 ≤ A * E t := mul_nonneg hA.le hnE
        dsimp [S, S']
        nlinarith [mul_nonneg (sub_pos.mpr hcb).le hnE, mul_nonneg hη.le hnF]) ht
    change -S t ≤ exp (-A * t) * (-S 0) at h
    rw [mul_neg] at h
    have hpositive : 0 < exp (-A * t) * S 0 := mul_pos (exp_pos _) hS0
    nlinarith
  have htail : ∀ᶠ t in atTop, k * E t < η := by
    have h : Tendsto (fun t => k * E t) atTop (𝓝 0) := by
      simpa only [mul_zero] using hE.const_mul k
    exact h.eventually (gt_mem_nhds hη)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 htail
  let T := max T₀ 0
  have hT : 0 ≤ T := le_max_right _ _
  have hmon : MonotoneOn S (Ici T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (fun t ht => (hderiv t (hT.trans ht)).continuousWithinAt.mono
        (Ici_subset_Ici.mpr hT))
      (fun t ht => (hderiv t (hT.trans (interior_subset ht))).mono
        (interior_subset.trans (Ici_subset_Ici.mpr hT)))
    intro t ht
    have htT : T ≤ t := interior_subset ht
    have hnE := (hs t (hT.trans htT)).2.2.2.1
    have hnF := (hs t (hT.trans htT)).2.2.2.2.2
    have hsmall := hT₀ t ((le_max_left _ _).trans htT)
    dsimp [S']
    exact add_nonneg (mul_nonneg (sub_pos.mpr hcb).le hnE)
      (mul_nonneg (sub_pos.mpr hsmall).le hnF)
  have hlim : Tendsto S atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hE.add (hF.const_mul c)
  have hle : S T ≤ 0 := ge_of_tendsto hlim
    ((eventually_ge_atTop T).mono fun t ht => hmon le_rfl ht ht)
  exact (not_lt_of_ge hle) (hSpos T hT)

private lemma attraction {p : Params} (hN : 1 < offspringNumber p)
    {E M F : ℝ → ℝ} (hs : IsSolution p E M F) (hinit : E 0 ≠ 0 ∨ F 0 ≠ 0) :
    Tendsto E atTop (𝓝 (positiveEquilibrium p).1) ∧
      Tendsto M atTop (𝓝 (positiveEquilibrium p).2.1) ∧
      Tendsto F atTop (𝓝 (positiveEquilibrium p).2.2) := by
  obtain ⟨hE, hF⟩ := (planar_dichotomy hN hs).resolve_left
    (fun h => extinction_excluded hN hs hinit h.1 h.2)
  have hshift : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_id
  have hmale := tendsto_of_hasDerivAt_mul_sub p.δM_pos
    (u := fun t => M (1 + t))
    (w := fun t => ((1 - p.ν) * p.νE / p.δM) * E (1 + t))
    (L := (positiveEquilibrium p).2.1) (fun t ht => by
      have hd := HasDerivAt.comp_const_add 1 t
        (((hs (1 + t) (by linarith)).2.1).hasDerivAt (Ici_mem_nhds (by linarith)))
      refine hd.congr_deriv ?_
      dsimp [maleField]
      rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ p.δM_pos.ne']) (by
      have h := (hE.comp hshift).const_mul ((1 - p.ν) * p.νE / p.δM)
      have heq : (1 - p.ν) * p.νE / p.δM * (positiveEquilibrium p).1 =
          (positiveEquilibrium p).2.1 := by dsimp [positiveEquilibrium]; ring
      simpa only [heq, Function.comp_def] using h)
  have hback : Tendsto (fun t : ℝ => t + (-1)) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_id
  exact ⟨hE, (hmale.comp hback).congr (fun t => congrArg M (by dsimp; ring)), hF⟩

private lemma local_female_bound {p : Params} (hN : 1 < offspringNumber p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E M F : ℝ → ℝ, IsSolution p E M F →
      |E 0 - (positiveEquilibrium p).1| + |M 0 - (positiveEquilibrium p).2.1| +
        |F 0 - (positiveEquilibrium p).2.2| < δ →
      ∀ t, 0 ≤ t → (positiveEquilibrium p).2.2 / 2 ≤ F t := by
  let R := (positiveEquilibrium p).2.2 / 2
  have hR : 0 < R := half_pos (positiveEquilibrium_pos hN).2.2
  have hw := weight_pos p
  have hw2 : 0 < energyWeight p + 2 := by linarith
  refine ⟨R / (energyWeight p + 2), div_pos hR hw2, ?_⟩
  intro E M F hs hinit t ht
  let x := |E 0 - (positiveEquilibrium p).1| + |M 0 - (positiveEquilibrium p).2.1| +
    |F 0 - (positiveEquilibrium p).2.2|
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have he : |E 0 - (positiveEquilibrium p).1| ≤ x := by
    dsimp [x]; linarith [abs_nonneg (M 0 - (positiveEquilibrium p).2.1),
      abs_nonneg (F 0 - (positiveEquilibrium p).2.2)]
  have hf : |F 0 - (positiveEquilibrium p).2.2| ≤ x := by
    dsimp [x]; linarith [abs_nonneg (E 0 - (positiveEquilibrium p).1),
      abs_nonneg (M 0 - (positiveEquilibrium p).2.1)]
  have he2 : (E 0 - (positiveEquilibrium p).1) ^ 2 ≤ x ^ 2 := by
    nlinarith [sq_abs (E 0 - (positiveEquilibrium p).1),
      abs_nonneg (E 0 - (positiveEquilibrium p).1)]
  have hf2 : (F 0 - (positiveEquilibrium p).2.2) ^ 2 ≤ x ^ 2 := by
    nlinarith [sq_abs (F 0 - (positiveEquilibrium p).2.2),
      abs_nonneg (F 0 - (positiveEquilibrium p).2.2)]
  have hV : energy p (E t) (F t) ≤ (energyWeight p + 1) * x ^ 2 := by
    have h := energy_antitone hs le_rfl ht ht
    dsimp [energy] at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left he2 hw.le]
  have hRx : (energyWeight p + 2) * x < R := by
    have h := (lt_div_iff₀ hw2).mp hinit
    nlinarith
  have hRsq : ((energyWeight p + 2) * x) ^ 2 < R ^ 2 := by
    nlinarith [mul_nonneg hw2.le hx]
  have hVlt : energy p (E t) (F t) < R ^ 2 := by
    have hcoef : energyWeight p + 1 ≤ (energyWeight p + 2) ^ 2 := by nlinarith
    have h := mul_le_mul_of_nonneg_right hcoef (sq_nonneg x)
    nlinarith
  have hferr : (F t - (positiveEquilibrium p).2.2) ^ 2 < R ^ 2 := by
    dsimp [energy] at hVlt
    nlinarith [mul_nonneg hw.le (sq_nonneg (E t - (positiveEquilibrium p).1))]
  dsimp [R] at hferr hR ⊢
  nlinarith

private lemma quadratic_rates {p : Params} (hN : 1 < offspringNumber p) :
    ∃ v lam : ℝ, 0 < v ∧ 0 < lam ∧ ∀ E M F : ℝ,
      (positiveEquilibrium p).2.2 / 2 ≤ F →
      -dissipation p E F + 2 * v * (M - (positiveEquilibrium p).2.1) * maleField p E M ≤
        -lam * (energy p E F + v * (M - (positiveEquilibrium p).2.1) ^ 2) := by
  let w := energyWeight p
  let r := femaleRatio p
  let k := p.βE / p.K
  let b := (1 - p.ν) * p.νE
  let A := w * k * (positiveEquilibrium p).2.2
  let Z := b ^ 2 / p.δM
  let v := A / (2 * (Z + 1))
  let c := w + 2 * r ^ 2
  let lam := min (A / (2 * (c + 1))) (min p.δF p.δM)
  have hw : 0 < w := weight_pos p
  have hk : 0 < k := div_pos p.βE_pos p.K_pos
  have hA : 0 < A := mul_pos (mul_pos hw hk) (positiveEquilibrium_pos hN).2.2
  have hZ : 0 ≤ Z := div_nonneg (sq_nonneg _) p.δM_pos.le
  have hv : 0 < v := div_pos hA (by positivity)
  have hc : 0 < c := by dsimp [c]; positivity
  have hlam : 0 < lam := lt_min (div_pos hA (by positivity)) (lt_min p.δF_pos p.δM_pos)
  have hvZ : v * Z ≤ A / 2 := by
    have hid : v * (2 * (Z + 1)) = A := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hld : lam ≤ p.δF := (min_le_right _ _).trans (min_le_left _ _)
  have hlm : lam ≤ p.δM := (min_le_right _ _).trans (min_le_right _ _)
  have hlc : lam * c ≤ A / 2 := by
    have h : lam * (2 * (c + 1)) ≤ A :=
      (le_div_iff₀ (show 0 < 2 * (c + 1) by positivity)).mp
        (min_le_left (A / (2 * (c + 1))) (min p.δF p.δM))
    nlinarith
  refine ⟨v, lam, hv, hlam, ?_⟩
  intro E M F hF
  let e := E - (positiveEquilibrium p).1
  let f := F - (positiveEquilibrium p).2.2
  let z := M - (positiveEquilibrium p).2.1
  let q := F - r * E
  have hfq : f = q + r * e := by
    dsimp [f, q, e, r]
    rw [(equilibrium_balance p).1]
    ring
  have hf2 : f ^ 2 ≤ 2 * q ^ 2 + 2 * r ^ 2 * e ^ 2 := by
    rw [hfq]
    nlinarith [sq_nonneg (q - r * e)]
  have hW : energy p E F + v * z ^ 2 ≤ c * e ^ 2 + 2 * q ^ 2 + v * z ^ 2 := by
    change w * e ^ 2 + f ^ 2 + v * z ^ 2 ≤ _
    dsimp [c]
    linarith
  have hD : 2 * p.δF * q ^ 2 + A * e ^ 2 ≤ dissipation p E F := by
    have hcoef : A ≤ 2 * w * k * F := by
      dsimp [A]
      nlinarith [mul_pos hw hk]
    have h := mul_le_mul_of_nonneg_right hcoef (sq_nonneg e)
    change 2 * p.δF * q ^ 2 + A * e ^ 2 ≤
      2 * p.δF * q ^ 2 + 2 * w * k * F * e ^ 2
    linarith
  have hm : maleField p E M = b * e - p.δM * z := by
    have hstar : p.δM * (positiveEquilibrium p).2.1 = b * (positiveEquilibrium p).1 := by
      dsimp [positiveEquilibrium, b]
      field_simp [p.δM_pos.ne']
    dsimp [maleField, b, e, z]
    linarith
  have hYoung : 2 * v * z * maleField p E M ≤ v * Z * e ^ 2 - v * p.δM * z ^ 2 := by
    have h := mul_nonneg (div_pos hv p.δM_pos).le (sq_nonneg (b * e - p.δM * z))
    have hid : v / p.δM * (b * e - p.δM * z) ^ 2 =
        v * Z * e ^ 2 - 2 * v * z * (b * e) + v * p.δM * z ^ 2 := by
      dsimp [Z]
      field_simp [p.δM_pos.ne']
      ring
    rw [hid] at h
    rw [hm]
    nlinarith only [h]
  have hdecay : -dissipation p E F + 2 * v * z * maleField p E M ≤
      -(A / 2 * e ^ 2 + 2 * p.δF * q ^ 2 + v * p.δM * z ^ 2) := by
    nlinarith only [hD, hYoung, mul_le_mul_of_nonneg_right hvZ (sq_nonneg e)]
  have hrate : lam * (energy p E F + v * z ^ 2) ≤
      A / 2 * e ^ 2 + 2 * p.δF * q ^ 2 + v * p.δM * z ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hW hlam.le
    have he := mul_le_mul_of_nonneg_right hlc (sq_nonneg e)
    have hq := mul_le_mul_of_nonneg_right hld (sq_nonneg q)
    have hz := mul_le_mul_of_nonneg_right hlm (mul_nonneg hv.le (sq_nonneg z))
    nlinarith only [h, he, hq, hz]
  linarith only [hdecay, hrate]

private lemma norm_comparison {w v : ℝ} (hw : 0 < w) (hv : 0 < v) (e z f : ℝ) :
    (|e| + |z| + |f|) ^ 2 ≤
        (3 * (1 + 1 / w + 1 / v)) * (w * e ^ 2 + v * z ^ 2 + f ^ 2) ∧
      w * e ^ 2 + v * z ^ 2 + f ^ 2 ≤ (w + v + 1) * (|e| + |z| + |f|) ^ 2 := by
  let W := w * e ^ 2 + v * z ^ 2 + f ^ 2
  let S := |e| + |z| + |f|
  have hwe := mul_nonneg hw.le (sq_nonneg e)
  have hwz := mul_nonneg hv.le (sq_nonneg z)
  have he : e ^ 2 ≤ W / w := (le_div_iff₀ hw).2 (by dsimp [W]; nlinarith [sq_nonneg f])
  have hz : z ^ 2 ≤ W / v := (le_div_iff₀ hv).2 (by dsimp [W]; nlinarith [sq_nonneg f])
  have hf : f ^ 2 ≤ W := by dsimp [W]; linarith
  have hsum : e ^ 2 + z ^ 2 + f ^ 2 ≤ (1 + 1 / w + 1 / v) * W := by
    calc
      _ ≤ W / w + W / v + W := add_le_add (add_le_add he hz) hf
      _ = _ := by ring
  have hS : S ^ 2 ≤ 3 * (e ^ 2 + z ^ 2 + f ^ 2) := by
    dsimp [S]
    nlinarith [sq_abs e, sq_abs z, sq_abs f, sq_nonneg (|e| - |z|),
      sq_nonneg (|e| - |f|), sq_nonneg (|z| - |f|)]
  have heS : e ^ 2 ≤ S ^ 2 := by
    dsimp [S]
    nlinarith [sq_abs e, abs_nonneg e, abs_nonneg z, abs_nonneg f]
  have hzS : z ^ 2 ≤ S ^ 2 := by
    dsimp [S]
    nlinarith [sq_abs z, abs_nonneg e, abs_nonneg z, abs_nonneg f]
  have hfS : f ^ 2 ≤ S ^ 2 := by
    dsimp [S]
    nlinarith [sq_abs f, abs_nonneg e, abs_nonneg z, abs_nonneg f]
  constructor
  · change S ^ 2 ≤ 3 * (1 + 1 / w + 1 / v) * W
    nlinarith only [hS, hsum]
  · change W ≤ (w + v + 1) * S ^ 2
    dsimp [W]
    nlinarith only [hfS, mul_le_mul_of_nonneg_left heS hw.le,
      mul_le_mul_of_nonneg_left hzS hv.le]

private lemma local_exponential {p : Params} (hN : 1 < offspringNumber p) :
    ∃ δ C lam : ℝ, 0 < δ ∧ 0 < lam ∧ ∀ E M F : ℝ → ℝ, IsSolution p E M F →
      |E 0 - (positiveEquilibrium p).1| + |M 0 - (positiveEquilibrium p).2.1| +
          |F 0 - (positiveEquilibrium p).2.2| < δ →
      ∀ t, 0 ≤ t →
        |E t - (positiveEquilibrium p).1| + |M t - (positiveEquilibrium p).2.1| +
            |F t - (positiveEquilibrium p).2.2| ≤
          C * exp (-lam * t) * (|E 0 - (positiveEquilibrium p).1| +
            |M 0 - (positiveEquilibrium p).2.1| + |F 0 - (positiveEquilibrium p).2.2|) := by
  obtain ⟨δ, hδ, hfemale⟩ := local_female_bound hN
  obtain ⟨v, a, hv, ha, hrates⟩ := quadratic_rates hN
  let w := energyWeight p
  let K := 3 * (1 + 1 / w + 1 / v)
  let B := w + v + 1
  let C := K * B + 1
  have hw : 0 < w := weight_pos p
  have hK : 0 < K := by dsimp [K]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hCsq : K * B ≤ C ^ 2 := by
    dsimp [C]
    nlinarith [mul_pos hK hB, sq_nonneg (K * B)]
  refine ⟨δ, C, a / 2, hδ, half_pos ha, ?_⟩
  intro E M F hs hinit t ht
  let W := fun t => energy p (E t) (F t) + v * (M t - (positiveEquilibrium p).2.1) ^ 2
  let S := fun t => |E t - (positiveEquilibrium p).1| + |M t - (positiveEquilibrium p).2.1| +
    |F t - (positiveEquilibrium p).2.2|
  have hderiv : ∀ t, 0 ≤ t → HasDerivWithinAt W
      (-dissipation p (E t) (F t) +
        2 * v * (M t - (positiveEquilibrium p).2.1) * maleField p (E t) (M t)) (Ici 0) t := by
    intro t ht
    have hm := (((hs t ht).2.1.sub_const (positiveEquilibrium p).2.1).pow 2).const_mul v
    refine ((energy_deriv hs ht).add hm).congr_deriv ?_
    ring
  have hW : W t ≤ exp (-a * t) * W 0 := le_exp_mul_of_hasDerivWithinAt_Ici hderiv
    (fun t ht => hrates (E t) (M t) (F t) (hfemale E M F hs hinit t ht)) ht
  have hnorm := (norm_comparison hw hv (E t - (positiveEquilibrium p).1)
    (M t - (positiveEquilibrium p).2.1) (F t - (positiveEquilibrium p).2.2)).1
  have hinitial := (norm_comparison hw hv (E 0 - (positiveEquilibrium p).1)
    (M 0 - (positiveEquilibrium p).2.1) (F 0 - (positiveEquilibrium p).2.2)).2
  have hnorm' : S t ^ 2 ≤ K * W t := by
    convert hnorm using 1
    dsimp [K, W, energy, w]
    ring
  have hinitial' : W 0 ≤ B * S 0 ^ 2 := by
    convert hinitial using 1
    dsimp [B, W, energy, w]
    ring
  have hsquare : S t ^ 2 ≤ K * B * exp (-a * t) * S 0 ^ 2 := by
    calc
      _ ≤ K * W t := hnorm'
      _ ≤ K * (exp (-a * t) * W 0) := mul_le_mul_of_nonneg_left hW hK.le
      _ ≤ K * (exp (-a * t) * (B * S 0 ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinitial' (exp_pos _).le) hK.le
      _ = _ := by ring
  have hexp : exp (-a * t) = exp (-(a / 2) * t) ^ 2 := by
    rw [← exp_nat_mul]
    congr 1
    ring
  have hfinal : S t ^ 2 ≤ (C * exp (-(a / 2) * t) * S 0) ^ 2 := by
    rw [hexp] at hsquare
    calc
      _ ≤ K * B * exp (-(a / 2) * t) ^ 2 * S 0 ^ 2 := hsquare
      _ = (K * B) * (exp (-(a / 2) * t) * S 0) ^ 2 := by ring
      _ ≤ C ^ 2 * (exp (-(a / 2) * t) * S 0) ^ 2 :=
        mul_le_mul_of_nonneg_right hCsq (sq_nonneg _)
      _ = _ := by ring
  change S t ≤ C * exp (-(a / 2) * t) * S 0
  have hnonneg : 0 ≤ C * exp (-(a / 2) * t) * S 0 := by dsimp [S]; positivity
  exact (sq_le_sq₀ (show 0 ≤ S t by dsimp [S]; positivity) hnonneg).mp hfinal

/-- **Global stability of the positive equilibrium when `𝒩 > 1`.** Let
`1 < offspringNumber p` and write `(E*, M*, F*) = positiveEquilibrium p`. Every solution of the
uncontrolled system in the nonnegative orthant with `E 0 ≠ 0` or `F 0 ≠ 0` tends to
`(E*, M*, F*)`. Moreover the equilibrium is exponentially stable: there are `δ > 0`, `C` and
`lam > 0` such that every such solution with `|E 0 - E*| + |M 0 - M*| + |F 0 - F*| < δ`
satisfies, for every `t ≥ 0`,

`|E t - E*| + |M t - M*| + |F t - F*| ≤ C e^{-lam t} (|E 0 - E*| + |M 0 - M*| + |F 0 - F*|)`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-A, Theorem 1 and Eq. (3). -/
public theorem globallyStable_positiveEquilibrium {p : Params} (hN : 1 < offspringNumber p) :
    (∀ E M F : ℝ → ℝ, IsSolution p E M F → (E 0 ≠ 0 ∨ F 0 ≠ 0) →
      Tendsto E atTop (𝓝 (positiveEquilibrium p).1) ∧
      Tendsto M atTop (𝓝 (positiveEquilibrium p).2.1) ∧
      Tendsto F atTop (𝓝 (positiveEquilibrium p).2.2)) ∧
    ∃ δ C lam : ℝ, 0 < δ ∧ 0 < lam ∧ ∀ E M F : ℝ → ℝ, IsSolution p E M F →
      |E 0 - (positiveEquilibrium p).1| + |M 0 - (positiveEquilibrium p).2.1| +
          |F 0 - (positiveEquilibrium p).2.2| < δ →
      ∀ t, 0 ≤ t →
        |E t - (positiveEquilibrium p).1| + |M t - (positiveEquilibrium p).2.1| +
            |F t - (positiveEquilibrium p).2.2| ≤
          C * exp (-lam * t) * (|E 0 - (positiveEquilibrium p).1| +
            |M 0 - (positiveEquilibrium p).2.1| + |F 0 - (positiveEquilibrium p).2.2|)
    := by
  exact ⟨fun E M F hs hinit => attraction hN hs hinit, local_exponential hN⟩


end Domains.Biology.Epidemiology.SterileInsectReleaseGloballyStablePositiveEquilibrium
