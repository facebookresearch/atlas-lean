/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Order.Bounds.Defs

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.FixedPoints

/-!
# Lowest-exposure-first vaccination

`lowestExposureFirst_asymptotically_optimal` bounds the relative attack-rate gap
and gives exponential estimates for the surviving population.
-/

@[expose] public section

namespace WantedExt.Biology.LowestExposureVaccinationWanted

open Filter
open scoped BigOperators

/-- Fixed parameters of the multigroup SIR model with a leaky vaccine. -/
structure Params (n : ℕ) where
  population : Fin (n + 1) → ℝ
  contact : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  susceptibility : Fin (n + 1) → ℝ
  infectivity : Fin (n + 1) → ℝ
  recovery : ℝ
  leakiness : ℝ

/-- The population, contact, and vaccine assumptions, including a nonzero contact row. -/
structure Params.Valid {n : ℕ} (P : Params n) : Prop where
  population_pos : ∀ j, 0 < P.population j
  population_sum : ∑ j, P.population j = 1
  contact_irreducible : P.contact.IsIrreducible
  no_zero_row : ∀ j, ∃ k, 0 < P.contact j k
  susceptibility_pos : ∀ j, 0 < P.susceptibility j
  infectivity_pos : ∀ j, 0 < P.infectivity j
  susceptibility_first : P.susceptibility 0 = 1
  infectivity_first : P.infectivity 0 = 1
  recovery_pos : 0 < P.recovery
  leakiness_pos : 0 < P.leakiness
  leakiness_lt_one : P.leakiness < 1

/-- The transmission coefficients `D_jk = σ_j η_k C_jk / N_k`. -/
noncomputable def Params.transmission {n : ℕ} (P : Params n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun j k => P.susceptibility j * P.infectivity k * P.contact j k / P.population k

/-- The exposure index `e_j = σ_j ∑ k, C_jk η_k`. -/
noncomputable def Params.exposure {n : ℕ} (P : Params n) (j : Fin (n + 1)) : ℝ :=
  P.susceptibility j * ∑ k, P.contact j k * P.infectivity k

/-- The library's next-generation number with `F = β D` and `V = γ Id`. -/
noncomputable def Params.reproductionNumber {n : ℕ} (P : Params n) (β : ℝ) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
    (β • P.transmission) (P.recovery • 1)

/-- Vaccination before the outbreak, with total coverage `v`. -/
def AdmissibleAllocation {n : ℕ} (P : Params n) (v : ℝ)
    (a : Fin (n + 1) → ℝ) : Prop :=
  (∀ j, 0 ≤ a j ∧ a j ≤ P.population j) ∧ ∑ j, a j = v

/-- The feasible final-size equations for vanishing initial infection. -/
def IsFinalSize {n : ℕ} (P : Params n) (β : ℝ)
    (a z : Fin (n + 1) → ℝ) : Prop :=
  (∀ j, 0 ≤ z j ∧ z j ≤ P.population j) ∧
    ∀ j, P.population j - z j =
      (P.population j - a j) *
          Real.exp (-(β / P.recovery * ∑ k, P.transmission j k * z k)) +
        a j * Real.exp (-(P.leakiness * β / P.recovery *
          ∑ k, P.transmission j k * z k))

/-- The attack rate is the sum of the infected population fractions. -/
noncomputable def attackRate {n : ℕ} (z : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j, z j

/-- Fill each group before the next, with clipping at zero and its population size. -/
noncomputable def lowestExposureFirst {n : ℕ} (P : Params n) (v : ℝ)
    (j : Fin (n + 1)) : ℝ :=
  min (P.population j) (max 0 (v - ∑ k, if k < j then P.population k else 0))

section Helpers

open Finset Real
open scoped Topology Matrix.Norms.Operator

variable {n : ℕ} {P : Params n} {v β : ℝ}
  {a z : Fin (n + 1) → ℝ}

private lemma greedy (hP : P.Valid) (hv : 0 ≤ v ∧ v ≤ 1) :
    AdmissibleAllocation P v (lowestExposureFirst P v) := by
  refine ⟨fun j => ⟨le_min (hP.population_pos j).le (le_max_left ..), min_le_left ..⟩, ?_⟩
  have aux (s : Finset (Fin (n + 1))) (hs : ∀ i ∈ s, ∀ j, j < i → j ∈ s) :
      ∑ i ∈ s, lowestExposureFirst P v i = min v (∑ i ∈ s, P.population i) := by
    induction s using Finset.induction_on_max with
    | empty => simp [min_eq_right hv.1]
    | insert i s hi ih =>
      have hn : i ∉ s := fun h => (hi i h).false
      have he : univ.filter (fun j => j < i) = s := by
        ext j
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => (mem_insert.mp (hs i (mem_insert_self ..) j h)).resolve_left h.ne,
          hi j⟩
      rw [sum_insert hn, sum_insert hn, ih (by
        intro k hk j hj
        exact (mem_insert.mp (hs k (mem_insert_of_mem hk) j hj)).resolve_left
          (hj.trans (hi k hk)).ne), lowestExposureFirst, ← sum_filter, he]
      have := hP.population_pos i
      grind
  simpa [hP.population_sum, min_eq_left hv.2] using aux univ (by simp)

private lemma greedy_max (hP : P.Valid) (hv : 0 ≤ v ∧ v ≤ 1) (ha : AdmissibleAllocation P v a)
    {w : Fin (n + 1) → ℝ} (hw : Antitone w) :
    ∑ i, a i * w i ≤ ∑ i, lowestExposureFirst P v i * w i := by
  let g := lowestExposureFirst P v
  have hg : AdmissibleAllocation P v g := greedy hP hv
  by_cases h : ∀ i, a i ≤ g i
  · have he : a = g := funext fun i => le_antisymm (h i) (by
      by_contra! hh
      have := sum_lt_sum (s := univ) (fun j _ => h j) ⟨i, mem_univ _, hh⟩
      linarith [ha.2, hg.2])
    rw [he]
  push Not at h
  let s := univ.filter fun i => g i < a i
  have hs : s.Nonempty := ⟨h.choose, mem_filter.mpr ⟨mem_univ _, h.choose_spec⟩⟩
  let k := s.min' hs
  have hk := (mem_filter.mp (s.min'_mem hs)).2
  have hfull : max 0 (v - ∑ j, if j < k then P.population j else 0) < P.population k := by
    exact (min_lt_iff.mp (hk.trans_le (ha.1 k).2)).resolve_left (lt_irrefl _)
  have hz (i) (hi : k < i) : g i ≤ 0 := by
    apply min_le_of_right_le
    refine max_le le_rfl (sub_nonpos.mpr ?_)
    rw [← sum_filter]
    have hsub : insert k (univ.filter fun j => j < k) ⊆ univ.filter fun j => j < i := by
      intro j hj
      simp only [mem_insert, mem_filter, mem_univ, true_and] at *
      rcases hj with rfl | hj
      · exact hi
      exact hj.trans hi
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => (hP.population_pos j).le))
    rw [sum_insert (by simp), sum_filter]
    linarith [le_max_right 0 (v - ∑ j, if j < k then P.population j else 0)]
  have hsum : ∑ i, a i * (w i - w k) ≤ ∑ i, g i * (w i - w k) := by
    refine sum_le_sum fun i _ => ?_
    rcases lt_trichotomy i k with hi | hi | hi
    · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hw hi.le))
      exact le_of_not_gt fun h' => hi.not_ge (min'_le s i (mem_filter.mpr ⟨mem_univ _, h'⟩))
    · simp [hi]
    exact mul_le_mul_of_nonpos_right ((hz i hi).trans (ha.1 i).1) (sub_nonpos.mpr (hw hi.le))
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, ha.2, hg.2] at hsum
  exact (sub_le_sub_iff_right _).mp hsum

private lemma trans_nn (hP : P.Valid) (i j) : 0 ≤ P.transmission i j :=
  div_nonneg (mul_nonneg (mul_pos (hP.susceptibility_pos i) (hP.infectivity_pos j)).le
    (hP.contact_irreducible.nonneg i j)) (hP.population_pos j).le

private lemma exposure_eq (hP : P.Valid) (i) :
    ∑ j, P.transmission i j * P.population j = P.exposure i := by
  rw [Params.exposure, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Params.transmission, div_mul_cancel₀ _ (hP.population_pos j).ne']
  ring

private lemma exposure_pos (hP : P.Valid) (i) : 0 < P.exposure i := by
  obtain ⟨j, hj⟩ := hP.no_zero_row i
  exact mul_pos (hP.susceptibility_pos i) (sum_pos'
    (fun k _ => mul_nonneg (hP.contact_irreducible.nonneg i k) (hP.infectivity_pos k).le)
    ⟨j, mem_univ _, mul_pos hj (hP.infectivity_pos j)⟩)

private lemma reproduction (hP : P.Valid) (ho : Monotone P.exposure) :
    Tendsto P.reproductionNumber atTop atTop ∧
    ∃ M : ℝ, 0 < M ∧ ∀ b : ℝ, 0 < b → P.reproductionNumber b ≤ M * b := by
  let D := P.transmission.map (algebraMap ℝ ℂ)
  have he (b : ℝ) : P.reproductionNumber b =
      (spectralRadius ℂ (((b / P.recovery) • P.transmission).map (algebraMap ℝ ℂ))).toReal := by
    have hinv : (P.recovery • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))⁻¹ =
        P.recovery⁻¹ • 1 := by
      refine Matrix.inv_eq_left_inv ?_
      rw [smul_mul_smul, mul_one, inv_mul_cancel₀ hP.recovery_pos.ne', one_smul]
    rw [Params.reproductionNumber, MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0,
      hinv, smul_mul_smul, mul_one, div_eq_mul_inv]
  have hr := hP.recovery_pos
  constructor
  · refine tendsto_atTop_mono' atTop ?_
      (tendsto_id.atTop_div_const hr |>.atTop_mul_const (exposure_pos hP 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    rw [he]
    change b / P.recovery * P.exposure 0 ≤ _
    have ht := div_pos hb hr
    have hl := Matrix.le_spectralRadius_of_smul_le_mulVec
      (K := (b / P.recovery) • P.transmission)
      (fun i j => mul_nonneg ht.le (trans_nn hP i j))
      (z := P.population) (fun j => (hP.population_pos j).le)
      (fun h => (hP.population_pos 0).ne' (congrFun h 0))
      (mul_nonneg ht.le (exposure_pos hP 0).le) (by
        intro i
        rw [Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          Matrix.mulVec, dotProduct, exposure_eq hP]
        have hi : P.population i ≤ 1 := hP.population_sum ▸
          single_le_sum (f := P.population) (fun j _ => (hP.population_pos j).le) (mem_univ i)
        exact (mul_le_of_le_one_right (mul_pos ht (exposure_pos hP 0)).le hi).trans
          (mul_le_mul_of_nonneg_left (ho (Fin.zero_le i)) ht.le))
    exact (ENNReal.ofReal_le_iff_le_toReal
      (ne_top_of_le_ne_top eNorm_ne_top (spectralRadius_le_eNorm ℂ _))).mp hl
  · refine ⟨(‖D‖ + 1) / P.recovery, by positivity, fun b hb => ?_⟩
    rw [he]
    have hm : ((b / P.recovery) • P.transmission).map (algebraMap ℝ ℂ) =
        (↑(b / P.recovery) : ℂ) • D := by
      ext i j
      simp [D]
    rw [hm]
    refine (ENNReal.toReal_mono eNorm_ne_top (spectralRadius_le_eNorm ℂ _)).trans ?_
    rw [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, norm_smul, Complex.norm_real,
      Real.norm_eq_abs,
      abs_of_pos (div_pos hb hr)]
    nlinarith [div_pos hb hr, show (‖D‖ + 1) / P.recovery * b =
      b / P.recovery * (‖D‖ + 1) by ring]

private noncomputable def force (P : Params n) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :=
  ∑ j, P.transmission i j * x j

private lemma force_mono (hP : P.Valid) {x y : Fin (n + 1) → ℝ} (h : x ≤ y) (i) :
    force P x i ≤ force P y i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (trans_nn hP i j)

private lemma force_scale (hP : P.Valid) (r : ℝ) (i) :
    force P (fun j => P.population j * r) i = P.exposure i * r := by
  simp only [force, ← mul_assoc, ← sum_mul, exposure_eq hP]

private lemma outbreak (hP : P.Valid) (ha : AdmissibleAllocation P v a)
    (hz : IsGreatest {w | IsFinalSize P β a w} z) (hb : 0 < β)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hs : ∀ i, exp (-(P.leakiness * β / P.recovery * (P.exposure i / 2))) ≤ q) :
    ∀ i, P.population i * (1 - q) ≤ z i := by
  let L := fun i => P.population i * (1 - q)
  have hL : L ≤ P.population := fun i =>
    mul_le_of_le_one_right (hP.population_pos i).le (by linarith)
  let _ : Fact (L ≤ P.population) := ⟨hL⟩
  let I := Set.Icc L P.population
  let f := fun (x : Fin (n + 1) → ℝ) i => P.population i -
    ((P.population i - a i) * exp (-(β / P.recovery * force P x i)) +
      a i * exp (-(P.leakiness * β / P.recovery * force P x i)))
  have hr := hP.recovery_pos
  have hl := hP.leakiness_pos
  have hf (x : I) : f x ∈ I := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have he : P.exposure i / 2 ≤ force P x i := by
        refine le_trans ?_ (force_mono hP x.property.1 i)
        dsimp [L]
        rw [force_scale hP]
        nlinarith [exposure_pos hP i]
      have hv := (exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left he (div_pos (mul_pos hl hb) hr).le))).trans (hs i)
      have hu : exp (-(β / P.recovery * force P x i)) ≤ q := by
        refine le_trans (exp_le_exp.mpr (neg_le_neg ?_)) hv
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_of_le_one_left hb.le hP.leakiness_lt_one.le) hr.le)
          ((half_pos (exposure_pos hP i)).le.trans he)
      dsimp [L, f]
      linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (ha.1 i).2),
        mul_le_mul_of_nonneg_left hv (ha.1 i).1]
    · exact sub_le_self _ (add_nonneg (mul_nonneg (sub_nonneg.mpr (ha.1 i).2) (exp_pos _).le)
        (mul_nonneg (ha.1 i).1 (exp_pos _).le))
  let F : I →o I := {
    toFun := fun x => ⟨f x, hf x⟩
    monotone' := by
      intro x y h i
      apply sub_le_sub_left
      have he := force_mono hP (show x.val ≤ y.val from h) i
      exact add_le_add (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left he (div_pos hb hr).le)))
        (sub_nonneg.mpr (ha.1 i).2)) (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left he (div_pos (mul_pos hl hb) hr).le)))
        (ha.1 i).1) }
  have hfix : IsFinalSize P β a F.gfp.val := by
    refine ⟨fun i => ⟨le_trans (mul_nonneg (hP.population_pos i).le
      (show 0 ≤ 1 - q by linarith)) (F.gfp.property.1 i), F.gfp.property.2 i⟩, fun i => ?_⟩
    have hi : f F.gfp.val i = F.gfp.val i := congrFun (congrArg Subtype.val F.map_gfp) i
    dsimp [f] at hi
    exact (congrArg (P.population i - ·) hi.symm).trans (sub_sub_cancel ..)
  exact le_trans F.gfp.property.1 (hz.2 hfix)

private lemma exp_estimate {x y q : ℝ} (h : y ≤ x) (hd : x - y ≤ q)
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) :
    exp (-x) ≤ exp (-y) ∧ exp (-y) ≤ exp (-x) * (1 + 2 * q) := by
  refine ⟨exp_le_exp.mpr (neg_le_neg h), ?_⟩
  have he : exp q ≤ 1 + 2 * q := by
    refine (exp_bound_div_one_sub_of_interval hq (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1 - q)]
    nlinarith
  calc
    _ = exp (-x) * exp (x - y) := by rw [← exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left ((exp_le_exp.mpr hd).trans he) (exp_pos _).le

private noncomputable def mainTerm (P : Params n) (b : ℝ) (a : Fin (n + 1) → ℝ) :=
  ∑ i, (a i * exp (-(P.leakiness * b / P.recovery * P.exposure i)) +
    (P.population i - a i) * exp (-(b / P.recovery * P.exposure i)))

private noncomputable def vaccinated (P : Params n) (b : ℝ) (a : Fin (n + 1) → ℝ) :=
  ∑ i, a i * exp (-(P.leakiness * b / P.recovery * P.exposure i))

private lemma main_pos (hP : P.Valid) (ha : AdmissibleAllocation P v a) (b : ℝ) :
    0 < mainTerm P b a := by
  apply sum_pos _ univ_nonempty
  intro i _
  rcases (ha.1 i).1.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_add, sub_zero]
    exact mul_pos (hP.population_pos i) (exp_pos _)
  exact add_pos_of_pos_of_nonneg (mul_pos h (exp_pos _))
    (mul_nonneg (sub_nonneg.mpr (ha.1 i).2) (exp_pos _).le)

private lemma survivors (hP : P.Valid) (ha : AdmissibleAllocation P v a)
    (hz : IsGreatest {w | IsFinalSize P β a w} z) (hb : 0 < β)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hs : ∀ i, exp (-(P.leakiness * β / P.recovery * (P.exposure i / 2))) ≤ q * q)
    (hd : ∀ i, β / P.recovery * P.exposure i * q ≤ 1) :
    mainTerm P β a ≤ 1 - attackRate z ∧
    1 - attackRate z ≤ mainTerm P β a * (1 + 2 * q) := by
  have low := outbreak hP ha hz hb (mul_nonneg hq hq) (by nlinarith) hs
  have hfinal : IsFinalSize P β a z := hz.1
  have hp := div_pos hb hP.recovery_pos
  have aux (i) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ β / P.recovery) :=
    exp_estimate (x := r * P.exposure i) (y := r * force P z i)
      (mul_le_mul_of_nonneg_left ((force_mono hP
        (show z ≤ P.population from fun j => (hfinal.1 j).2) i).trans_eq (exposure_eq hP i)) hr)
      (by
        have hi := force_mono hP low i
        rw [force_scale hP] at hi
        have ht := (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hr' (exposure_pos hP i).le) hq).trans (hd i)
        linarith only [mul_le_mul_of_nonneg_left hi hr, mul_le_mul_of_nonneg_right ht hq])
      hq hq'
  have hu (i) := aux i _ hp.le le_rfl
  have hv (i) := aux i _ (div_pos (mul_pos hP.leakiness_pos hb) hP.recovery_pos).le
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hb.le hP.leakiness_lt_one.le)
      hP.recovery_pos.le)
  rw [attackRate, ← hP.population_sum, ← sum_sub_distrib, hP.population_sum, mainTerm, sum_mul]
  constructor
  · refine sum_le_sum fun i _ => ?_
    rw [hfinal.2, add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu i).1 (sub_nonneg.mpr (ha.1 i).2))
      (mul_le_mul_of_nonneg_left (hv i).1 (ha.1 i).1)
  · refine sum_le_sum fun i _ => ?_
    rw [hfinal.2, add_comm, add_mul, mul_assoc, mul_assoc (P.population i - a i)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hv i).2 (ha.1 i).1)
      (mul_le_mul_of_nonneg_left (hu i).2 (sub_nonneg.mpr (ha.1 i).2))

private lemma uniform (hP : P.Valid) (ho : Monotone P.exposure) (v : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℝ in atTop,
      0 < b ∧ exp (-(c * b)) ≤ 1 / 2 ∧
      exp (-(b / P.recovery * P.exposure 0)) ≤
        exp (-(P.leakiness * b / P.recovery * P.exposure 0)) * exp (-(c * b)) ∧
      ∀ a z, AdmissibleAllocation P v a →
        IsGreatest {w | IsFinalSize P b a w} z →
        mainTerm P b a ≤ 1 - attackRate z ∧
        1 - attackRate z ≤ mainTerm P b a * (1 + 2 * exp (-(c * b))) := by
  have hr := hP.recovery_pos
  have hl := hP.leakiness_pos
  have he := exposure_pos hP 0
  have hd := sub_pos.mpr hP.leakiness_lt_one
  let c := min (P.leakiness / P.recovery * P.exposure 0 / 4)
    ((1 - P.leakiness) / P.recovery * P.exposure 0)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  have hlim : Tendsto (fun b : ℝ => exp (-(c * b))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))
  have hm : ∀ᶠ b : ℝ in atTop, ∀ i, b / P.recovery * P.exposure i * exp (-(c * b)) ≤ 1 := by
    refine eventually_all.mpr fun i => ?_
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).mul_const
      (P.exposure i / P.recovery)
    rw [zero_mul] at ht
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with b hb
    simp only [rpow_one, neg_mul] at hb
    convert hb.le using 1
    ring
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hm] with b hb hq hm'
  refine ⟨hb, le_of_lt hq, ?_, fun a z ha hz =>
    survivors hP ha hz hb (exp_pos _).le (le_of_lt hq) ?_ hm'⟩
  · rw [← exp_add, exp_le_exp]
    have hh : c ≤ (1 - P.leakiness) / P.recovery * P.exposure 0 := min_le_right ..
    have ht := mul_le_mul_of_nonneg_right hh hb.le
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht]
  · intro i
    rw [← exp_add, exp_le_exp]
    have hh : c ≤ P.leakiness / P.recovery * P.exposure 0 / 4 := min_le_left ..
    have ht := mul_le_mul_of_nonneg_right hh hb.le
    have hu := mul_le_mul_of_nonneg_left (ho (Fin.zero_le i)) (div_pos (mul_pos hl hb) hr).le
    simp only [div_eq_mul_inv] at ht hu ⊢
    linarith only [ht, hu]

private lemma comparison (hP : P.Valid) (ho : Monotone P.exposure) (hv : 0 ≤ v ∧ v ≤ 1)
    (hv' : 0 < v) (hb : 0 < β) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hd : exp (-(β / P.recovery * P.exposure 0)) ≤
      exp (-(P.leakiness * β / P.recovery * P.exposure 0)) * q) :
    let g := lowestExposureFirst P v
    let V := vaccinated P β g
    0 < V ∧ V ≤ mainTerm P β g ∧
      ∀ a, AdmissibleAllocation P v a →
        mainTerm P β a * (1 + 2 * q) ≤ V * (1 + (2 + 2 / g 0) * q) := by
  intro g V
  have hg : AdmissibleAllocation P v g := greedy hP hv
  have h0 : 0 < g 0 := by
    simp [g, lowestExposureFirst, hP.population_pos, hv']
  let w := fun i => exp (-(P.leakiness * β / P.recovery * P.exposure i))
  have hw : Antitone w := fun _ _ hij => exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (ho hij) (div_pos (mul_pos hP.leakiness_pos hb) hP.recovery_pos).le))
  have hV : g 0 * w 0 ≤ V := single_le_sum (f := fun i => g i * w i)
    (fun i _ => mul_nonneg (hg.1 i).1 (exp_pos _).le) (mem_univ 0)
  have hpos := (mul_pos h0 (exp_pos _)).trans_le hV
  refine ⟨hpos, ?_, fun a ha => ?_⟩
  · exact sum_le_sum fun i _ => le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr (hg.1 i).2) (exp_pos _).le)
  have hU : ∑ i, (P.population i - a i) * exp (-(β / P.recovery * P.exposure i)) ≤
      V / g 0 * q := by
    calc
      _ ≤ ∑ i, P.population i * exp (-(β / P.recovery * P.exposure 0)) := by
        refine sum_le_sum fun i _ => mul_le_mul (sub_le_self _ (ha.1 i).1) ?_
          (exp_pos _).le (hP.population_pos i).le
        exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
          (ho (Fin.zero_le i)) (div_pos hb hP.recovery_pos).le))
      _ ≤ w 0 * q := by rw [← sum_mul, hP.population_sum, one_mul]; exact hd
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ h0).mpr (by rwa [mul_comm])) hq
  have hm : mainTerm P β a ≤ V + V / g 0 * q := by
    rw [mainTerm, sum_add_distrib]
    exact add_le_add (greedy_max hP hv ha hw) hU
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 1 + 2 * q)).trans ?_
  have ht := mul_le_mul_of_nonneg_left (show 1 + 2 * q ≤ 2 by linarith)
    (show 0 ≤ V / g 0 * q by positivity)
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

private lemma ratio {x y K q : ℝ} (hy : 0 < y) (hl : y ≤ x)
    (hu : x ≤ y * (1 + K * q)) (hq : 0 ≤ q) :
    ‖x / y - 1‖ ≤ K * ‖q‖ := by
  rw [Real.norm_of_nonneg (sub_nonneg.mpr ((one_le_div hy).mpr hl)), Real.norm_of_nonneg hq,
    sub_le_iff_le_add', div_le_iff₀ hy, mul_comm _ y]
  exact hu

private lemma zero_unique (ha : AdmissibleAllocation P 0 a) : a = 0 := by
  funext i
  exact le_antisymm ((single_le_sum (f := a) (fun j _ => (ha.1 j).1)
    (mem_univ i)).trans_eq ha.2) (ha.1 i).1

end Helpers

/-- Lowest-exposure-first vaccination is asymptotically optimal for the multigroup SIR
model with leaky vaccine: its excess attack rate, relative to survivors under an optimal
allocation, is `O(exp(-c R₀))` for some `c > 0`. Only transmission `β` varies; all model
parameters and total coverage are fixed. Groups are indexed from zero and sorted by exposure;
the clipped prefix formula includes ties, zero coverage, and full coverage.

The epidemic final size is specified as the greatest feasible root in the componentwise order,
selecting the outbreak branch reached from vanishing positive initial infection rather than
an arbitrary root of the final-size equations. This multigroup vaccinated relation extends
the scalar relation in `MathlibExt.Biology.Epidemiology.SIR.IsSolution.final_size_eq`.
The optimizing allocation may depend on `β`. The limit `R₀ → ∞` is expressed by `β → ∞`
together with divergence of the library's next-generation number.

Sources: N. Gavish and G. Katriel, "Optimal vaccination at high reproductive numbers:
sharp transitions and counterintuitive allocations", Proc. R. Soc. B 289 (2022), 20221525,
https://doi.org/10.1098/rspb.2022.1525; arXiv:2202.03909,
https://doi.org/10.48550/arXiv.2202.03909, Section 2, Theorem 1, Sections 5.2–5.3,
and Appendix A. For each fixed admissible allocation, the survivor fraction divided by the
sum of vaccinated and unvaccinated exponential survivor terms is `1 + O(exp(-c β))` for some
`c > 0`. For positive coverage, the greedy allocation has the same expansion with only the
vaccinated survivor terms in the denominator. The two-term expansion corrects the source's
printed vaccinated-only lemma for arbitrary allocations. -/
public theorem lowestExposureFirst_asymptotically_optimal
    (n : ℕ) (P : Params n) (hP : P.Valid) (v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1)
    (hordered : Monotone P.exposure)
    (z : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hfinal : ∀ β, 0 < β → ∀ a, AdmissibleAllocation P v a →
      IsGreatest {w | IsFinalSize P β a w} (z β a))
    (aOpt : ℝ → Fin (n + 1) → ℝ)
    (hopt_admissible : ∀ β, 0 < β → AdmissibleAllocation P v (aOpt β))
    (hopt : ∀ β, 0 < β → ∀ a, AdmissibleAllocation P v a →
      attackRate (z β (aOpt β)) ≤ attackRate (z β a)) :
    AdmissibleAllocation P v (lowestExposureFirst P v) ∧
      Tendsto P.reproductionNumber atTop atTop ∧
      (∃ c : ℝ, 0 < c ∧
        Asymptotics.IsBigO atTop
          (fun β => (attackRate (z β (lowestExposureFirst P v)) -
            attackRate (z β (aOpt β))) / (1 - attackRate (z β (aOpt β))))
          (fun β => Real.exp (-(c * P.reproductionNumber β)))) ∧
      (∀ a : Fin (n + 1) → ℝ, AdmissibleAllocation P v a →
        ∃ c : ℝ, 0 < c ∧
          Asymptotics.IsBigO atTop
            (fun β => (1 - attackRate (z β a)) /
              (∑ j, (a j * Real.exp (-(P.leakiness * β / P.recovery * P.exposure j)) +
                (P.population j - a j) *
                  Real.exp (-(β / P.recovery * P.exposure j)))) - 1)
            (fun β => Real.exp (-(c * β)))) ∧
      (0 < v → ∃ c : ℝ, 0 < c ∧
        Asymptotics.IsBigO atTop
          (fun β => (1 - attackRate (z β (lowestExposureFirst P v))) /
            (∑ j, lowestExposureFirst P v j *
              Real.exp (-(P.leakiness * β / P.recovery * P.exposure j))) - 1)
          (fun β => Real.exp (-(c * β))))
    := by
  obtain ⟨hR, M, hM, hupper⟩ := reproduction hP hordered
  obtain ⟨c, hc, hev⟩ := uniform hP hordered v
  let g := lowestExposureFirst P v
  have hg : AdmissibleAllocation P v g := greedy hP hv
  refine ⟨hg, hR, ?_, ?_, ?_⟩
  · refine ⟨c / M, div_pos hc hM, ?_⟩
    rcases hv.1.eq_or_lt with hv0 | hv'
    · subst v
      refine Asymptotics.isBigO_iff.mpr ⟨0, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      simp [zero_unique (hopt_admissible b hb),
        show lowestExposureFirst P 0 = 0 from zero_unique hg]
    refine Asymptotics.isBigO_iff.mpr ⟨2 + 2 / g 0, ?_⟩
    filter_upwards [hev] with b h
    obtain ⟨hb, hq, hd, hs⟩ := h
    obtain ⟨hpos, hl, hu⟩ := comparison hP hordered hv hv' hb (Real.exp_pos _).le hq hd
    have ha := hopt_admissible b hb
    have hlow := hl.trans (hs g _ hg (hfinal b hb g hg)).1
    have hhigh := (hs _ _ ha (hfinal b hb _ ha)).2.trans (hu _ ha)
    have hle := hopt b hb g hg
    have hden : vaccinated P b g ≤ 1 - attackRate (z b (aOpt b)) :=
      hlow.trans (sub_le_sub_left hle _)
    have hK : 0 ≤ 2 + 2 / g 0 := by
      have := (hg.1 0).1
      positivity
    rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hle) (hpos.le.trans hden)),
      Real.norm_of_nonneg (Real.exp_pos _).le, div_le_iff₀ (hpos.trans_le hden)]
    have hexp : Real.exp (-(c * b)) ≤ Real.exp (-(c / M * P.reproductionNumber b)) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      exact (mul_le_mul_of_nonneg_left (hupper b hb) (div_pos hc hM).le).trans_eq
        (by field_simp)
    have ht := mul_le_mul (mul_le_mul_of_nonneg_left hexp hK) hden hpos.le
      (mul_nonneg hK (Real.exp_pos _).le)
    change attackRate (z b g) - _ ≤ _
    change 1 - attackRate (z b (aOpt b)) ≤
      vaccinated P b g * (1 + (2 + 2 / g 0) * Real.exp (-(c * b))) at hhigh
    linarith only [ht, hhigh, hlow]
  · intro a ha
    refine ⟨c, hc, Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩⟩
    filter_upwards [hev] with b h
    obtain ⟨hb, _, _, hs⟩ := h
    obtain ⟨hl, hu⟩ := hs a _ ha (hfinal b hb a ha)
    exact ratio (main_pos hP ha b) hl hu (Real.exp_pos _).le
  · intro hv'
    refine ⟨c, hc, Asymptotics.isBigO_iff.mpr ⟨2 + 2 / g 0, ?_⟩⟩
    filter_upwards [hev] with b h
    obtain ⟨hb, hq, hd, hs⟩ := h
    obtain ⟨hpos, hl, hu⟩ := comparison hP hordered hv hv' hb (Real.exp_pos _).le hq hd
    obtain ⟨hl', hu'⟩ := hs g _ hg (hfinal b hb g hg)
    exact ratio hpos (hl.trans hl') (hu'.trans (hu g hg)) (Real.exp_pos _).le

end WantedExt.Biology.LowestExposureVaccinationWanted
