/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBDRight

import MathlibExt.Probability.Distributions.Gamma
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Joint Gaussian limit for spanning segments

`tendsto_standardized_spanning_blocks` proves joint convergence to independent standard
normals for standardized counts in a fixed number of disjoint blocks of one Kingman tree.
The theorem assumes the scaling regime and eventual conditional signs. The comparison below
only needs the scaling regime.

Finite grids approximate the sum of the two reaches from above. On a grid, a merger or a
crossover may change several pairs' predicted detection probabilities at once. We bound the
resulting error in the joint characteristic function by tracking how many lineages each two
pairs occupy. After normalization the error vanishes as the sample becomes sparse. A Taylor
estimate then gives the Gaussian characteristic function.

Source: S. D. Temple and E. A. Thompson, *Identity-by-descent segments in large samples*,
Theoretical Population Biology (2025), Theorem 4.3.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open ProbabilityTheory.FiniteFamily
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD

namespace WantedExt.Biology.PopulationGenetics.Coalescent.DetectableIBD

open Finset

noncomputable section

variable {n d : ℕ} {ι : Type} [Fintype ι]

-- A flag records that a reach exceeds a specified grid threshold, including equality.
-- The state keeps the surviving flags for each pair.
private abbrev Flag (d : ℕ) := Bool × Fin d
private abbrev State (ι : Type) (d : ℕ) := ι → Finset (Flag d)
private abbrev Epoch (n : ℕ) := ↥(Icc 2 n)
private abbrev Noise (n : ℕ) := Bool × KingmanBranch n

private local instance instClockLaw : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

private def readGrid (s : ι → LineagePair n) (N δ : ℝ) (ω : Outcome n) : State ι d :=
  fun i => univ.filter fun a =>
    ENNReal.ofReal ((a.2.val + 1 : ℝ) * δ) ≤ reach N (s i) a.1 ω

omit [Fintype ι] in
private lemma grid_meas [Finite ι] (s : ι → LineagePair n) (N δ : ℝ) (A : State ι d) :
    MeasurableSet {ω | A ≤ readGrid s N δ ω} := by
  have eq : {ω | A ≤ readGrid s N δ ω} =
      ⋂ i, ⋂ a ∈ A i, {ω | ENNReal.ofReal ((a.2.val + 1 : ℝ) * δ) ≤ reach N (s i) a.1 ω} := by
    ext ω
    simp [Pi.le_def, Finset.subset_iff, readGrid]
  rw [eq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun a =>
    MeasurableSet.iInter fun _ => measurableSet_le measurable_const (measurable_reach ..)

-- To satisfy every test in A, a single branch clock has to exceed the largest
-- requested threshold among all paths that use it.
private def depth (s : ι → LineagePair n) (h : RankedHistory n) (A : State ι d)
    (j : Noise n) : ℕ :=
  univ.sup fun i => (A i).sup fun a =>
    if j.1 = a.1 ∧ j.2 ∈ pairPath h (s i).val then a.2.val + 1 else 0

private lemma depth_le (s : ι → LineagePair n) (h : RankedHistory n) (A : State ι d)
    (j : Noise n) (r : ℕ) :
    depth s h A j ≤ r ↔ ∀ i, ∀ a ∈ A i, j.1 = a.1 → j.2 ∈ pairPath h (s i).val →
      a.2.val + 1 ≤ r := by
  simp only [depth, Finset.sup_le_iff, mem_univ, true_implies]
  refine forall_congr' fun i => forall_congr' fun a => forall_congr' fun _ => ?_
  split <;> simp_all

private def window (D : ℕ) (x : ℝ) := if D = 0 ∨ x ≤ 0 then Set.univ else Set.Ici (D * x)

private lemma window_mass (D : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure 1).real (window D x) = Real.exp (-(D * x)) := by
  by_cases hz : D = 0 ∨ x ≤ 0
  · rcases hz with rfl | hz
    · simp [window]
    · simp [window, hz.antisymm hx]
  have : NullSingletonClass (expMeasure 1) := by unfold expMeasure gammaMeasure; infer_instance
  rw [window, ite_eq_right hz, ← measureReal_congr Ioi_ae_eq_Ici, ← Set.compl_Iic,
    measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real, cdf_expMeasure_eq one_pos,
    ite_eq_left (by positivity), one_mul, sub_sub_cancel]

private lemma grid_section (s : ι → LineagePair n) (A : State ι d) {N δ : ℝ}
    (hδ : 0 < δ) (t : Epoch n → ℝ) (h : RankedHistory n) :
    {u | A ≤ readGrid s N δ ((t, h), u)} = Set.univ.pi fun j : Noise n =>
      window (depth s h A j) (δ * (N * (kingmanBranchLength n t j.2 : ℝ))) := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Pi.le_def,
    Finset.subset_iff, readGrid, mem_filter, mem_univ, true_and, reach, le_iInf_iff]
  constructor
  · intro H j
    let r := N * (kingmanBranchLength n t j.2 : ℝ)
    change u j ∈ window _ (δ * r)
    unfold window
    split
    · exact Set.mem_univ _
    rename_i hn
    have hr : 0 < r := pos_of_mul_pos_right (lt_of_not_ge (not_or.mp hn).2) hδ.le
    have hd := (not_or.mp hn).1
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ
      (show (univ : Finset ι).Nonempty from by
        by_contra! he
        simp [depth, he] at hd)
      (fun i => (A i).sup fun a =>
        if j.1 = a.1 ∧ j.2 ∈ pairPath h (s i).val then a.2.val + 1 else 0)
    unfold depth at hd ⊢
    rw [hi] at hd ⊢
    obtain ⟨a, ha, he⟩ := exists_mem_eq_sup (A i)
      (by by_contra! he; simp [he] at hd)
      (fun a => if j.1 = a.1 ∧ j.2 ∈ pairPath h (s i).val then a.2.val + 1 else 0)
    rw [he] at hd ⊢
    split at hd
    · rename_i hc
      have hu := H i ha j.2
      rw [ite_eq_left ⟨hc.2, hr⟩, ← hc.1] at hu
      have hp : 0 < (a.2.val + 1 : ℝ) * δ := by positivity
      rw [ite_eq_left hc, Set.mem_Ici, Nat.cast_add, Nat.cast_one, ← mul_assoc]
      exact (le_div_iff₀ hr).mp ((ENNReal.ofReal_le_ofReal_iff'.mp hu).resolve_right hp.not_ge)
    · contradiction
  · intro H i a ha b
    split
    · rename_i hc
      let j : Noise n := (a.1, b)
      have hle : a.2.val + 1 ≤ depth s h A j :=
        (depth_le s h A j _).mp le_rfl i a ha rfl hc.1
      have hu := H j
      have hp := mul_pos hδ hc.2
      rw [window, ite_eq_right (not_or.mpr ⟨by omega, hp.not_ge⟩), Set.mem_Ici] at hu
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ hc.2, mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hp.le) hu
    · exact le_top

private def cost (s : ι → LineagePair n) (h : RankedHistory n) (A : State ι d)
    (k : Epoch n) : ℝ :=
  ∑ j : Fin k, ∑ b : Bool, (depth s h A (b, ⟨k, j⟩) : ℝ)

private def weight (s : ι → LineagePair n) (x : ℝ) (h : RankedHistory n) (A : State ι d)
    (k : Epoch n) : ℝ :=
  (k.val.choose 2 : ℝ) / ((k.val.choose 2 : ℝ) + x * cost s h A k)

private lemma grid_mass (s : ι → LineagePair n) (A : State ι d) {N δ : ℝ}
    (hN : 0 < N) (hδ : 0 < δ) (h : RankedHistory n) :
    (∫ t, (Measure.pi fun _ : Noise n => expMeasure 1).real
      {u | A ≤ readGrid s N δ ((t, h), u)} ∂piMeasure n) =
      ∏ k, weight s (δ * N) h A k := by
  have hnonneg : ∀ᵐ t ∂piMeasure n, ∀ k, 0 ≤ t k :=
    ae_all_iff.mpr fun k => ae_nonneg_of_hasLaw_expMeasure
      (KingmanTimes.choose_two_pos k.2) (measurePreserving_eval
        (fun i : Epoch n => expMeasure (i.val.choose 2 : ℝ)) k).hasLaw
  let f := fun (k : Epoch n) (t : ℝ) => Real.exp (-(δ * N * cost s h A k * t))
  calc
    _ = ∫ t, ∏ k, f k (t k) ∂piMeasure n := by
      apply integral_congr_ae
      filter_upwards [hnonneg] with t ht
      rw [grid_section s A hδ, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
        Fintype.prod_prod_type, Finset.prod_comm]
      simp only [Fintype.prod_sigma]
      refine prod_congr rfl fun k _ => ?_
      unfold f cost
      rw [mul_sum, sum_mul, ← sum_neg_distrib, Real.exp_sum]
      refine prod_congr rfl fun j _ => ?_
      rw [mul_sum, sum_mul, ← sum_neg_distrib, Real.exp_sum]
      refine prod_congr rfl fun b _ => ?_
      rw [← measureReal_def, window_mass _ (by positivity)]
      simp only [kingmanBranchLength, Real.coe_toNNReal _ (ht _)]
      ring_nf
    _ = _ := by
      rw [piMeasure, integral_fintype_prod_eq_prod f]
      refine prod_congr rfl fun k _ => ?_
      have hp := KingmanTimes.choose_two_pos k.2
      have hc : 0 ≤ cost s h A k := by unfold cost; positivity
      simpa [f, weight, expMeasure] using
        integral_pow_mul_exp_neg_mul_gammaMeasure (a := 1) (c := δ * N * cost s h A k)
          one_pos hp (by positivity) 0

open scoped Classical in
private lemma grid_integral (s : ι → LineagePair n) (A : State ι d) {N δ : ℝ}
    (hN : 0 < N) (hδ : 0 < δ) :
    (∫ ω, if A ≤ readGrid s N δ ω then (1 : ℝ) else 0 ∂law n) =
      (Fintype.card (RankedHistory n) : ℝ)⁻¹ *
        ∑ h, ∏ k, weight s (δ * N) h A k := by
  let E := {ω | A ≤ readGrid s N δ ω}
  have he := grid_meas s N δ A
  have hi : Integrable (E.indicator (fun _ => (1 : ℝ))) (law n) :=
    (integrable_const _).indicator he
  rw [show (fun ω => if A ≤ readGrid s N δ ω then (1 : ℝ) else 0) =
      E.indicator (fun _ => (1 : ℝ)) by ext; simp [Set.indicator, E]]
  rw [law, integral_prod _ hi, kingmanGenealogyMeasure, integral_prod_symm _ hi.integral_prod_left,
    integral_fintype Integrable.of_finite, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [measureReal_def, randomJoining_singleton_eq_inv, ← card_rankedHistory, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, ← grid_mass s A hN hδ h]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have hm := (measurable_const (a := (t, h)) |>.prodMk measurable_id) he
  dsimp only
  rw [← integral_indicator_one]
  · simp [Set.indicator, E]
  · exact hm

-- Principal upper sets span the real functions on a finite partially ordered set.
-- Thus the joint survival probabilities determine every grid expectation.
open scoped Classical in
private lemma expansion {α : Type} [PartialOrder α] [DecidableLE α] [Fintype α] (F : α → ℝ) :
    ∃ c : α → ℝ, ∀ S, F S = ∑ A, c A * if A ≤ S then 1 else 0 := by
  let c : α → ℝ := WellFounded.fix (wellFounded_lt) fun S rec =>
    F S - ∑ A : {A // A < S}, rec A.val A.property
  refine ⟨c, fun S => ?_⟩
  have hc : c S = F S - ∑ A : {A // A < S}, c A.val := by
    unfold c
    rw [WellFounded.fix_eq]
  rw [(sub_eq_iff_eq_add.mp hc.symm)]
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  rw [← add_sum_erase _ _ (show S ∈ univ.filter (· ≤ S) by simp)]
  congr 1
  exact sum_bij (fun A _ => A.val) (fun A _ => by simp [A.property.le, A.property.ne])
    (fun _ _ _ _ h => Subtype.ext h) (fun a ha => by
      simp only [mem_erase, mem_filter, mem_univ, true_and] at ha
      exact ⟨⟨a, lt_of_le_of_ne ha.2 ha.1⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)

private def trim (a : Flag d) (T : Finset (Flag d)) :=
  T.filter fun b => a.1 = b.1 → b.2 < a.2

private def cut (s : ι → LineagePair n) (h : RankedHistory n) (b : KingmanBranch n)
    (a : Flag d) (S : State ι d) : State ι d :=
  fun i => if b ∈ pairPath h (s i).val then trim a (S i) else S i

private abbrev stepK (t : ℕ) (ht : t < n - 1) : Epoch n :=
  ⟨n - t, mem_Icc.mpr ⟨by omega, by omega⟩⟩

omit [Fintype ι] in
private lemma cut_le (s : ι → LineagePair n) (h : RankedHistory n) (b : KingmanBranch n)
    (a : Flag d) (S : State ι d) : cut s h b a S ≤ S := by
  intro i
  unfold cut trim
  split
  · exact filter_subset _ _
  · exact le_rfl

private lemma le_cut (s : ι → LineagePair n) (h : RankedHistory n) (b : KingmanBranch n)
    (a : Flag d) {A S : State ι d} (hs : A ≤ S) :
    A ≤ cut s h b a S ↔ depth s h A (a.1, b) ≤ a.2.val := by
  rw [depth_le]
  constructor
  · intro H i c hc he hb
    have ht := H i hc
    simp only [cut, ite_eq_left hb, trim, mem_filter] at ht
    exact ht.2 he
  · intro H i c hc
    unfold cut
    split
    · rename_i hb
      exact mem_filter.mpr ⟨hs i hc, fun he => H i c hc he hb⟩
    · exact hs i hc

private lemma card_lt_fin (r : ℕ) (hr : r ≤ d) :
    #{j : Fin d | j.val < r} = r := by
  rcases hr.eq_or_lt with rfl | h
  · simp
  · exact (show univ.filter (fun j : Fin d => j.val < r) = Iio (⟨r, h⟩ : Fin d) by
      ext; simp [Fin.lt_def]) ▸ Fin.card_Iio (⟨r, h⟩ : Fin d)

open scoped Classical in
private lemma cut_cost (s : ι → LineagePair n) (h : RankedHistory n) (k : Epoch n)
    (A S : State ι d) (v : ℝ) :
    (∑ j : Fin k, ∑ a : Flag d,
      ((if A ≤ S then v else 0) - if A ≤ cut s h ⟨k, j⟩ a S then v else 0)) =
      cost s h A k * (if A ≤ S then v else 0) := by
  by_cases hs : A ≤ S
  · simp only [cost, sum_mul, Fintype.sum_prod_type, ite_eq_left hs]
    refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
    let r := depth s h A (b, ⟨k, j⟩)
    have hr : r ≤ d := (depth_le ..).mpr fun _ a _ _ _ => a.2.isLt
    rw [← show (∑ u : Fin d with u.val < r, v) = (r : ℝ) * v by
      rw [sum_const, card_lt_fin r hr, nsmul_eq_mul], sum_filter]
    refine sum_congr rfl fun u _ => ?_
    simp only [le_cut _ _ _ _ hs, r]
    split <;> simp_all [not_lt, not_le]
  · have hn (j : Fin k) (a : Flag d) : ¬ A ≤ cut s h ⟨k, j⟩ a S :=
      fun H => hs (H.trans (cut_le _ _ _ _ _))
    simp [hs, hn]

private def splice (t : ℕ) (h g : RankedHistory n) : RankedHistory n :=
  fun i => if i.val < t then h i else g i

private def tailW (s : ι → LineagePair n) (x : ℝ) (A : State ι d)
    (t : ℕ) (h : RankedHistory n) :=
  ∏ k : Epoch n, if t ≤ n - k.val then weight s x h A k else 1

private def coeff (s : ι → LineagePair n) (x : ℝ) (A : State ι d)
    (t : ℕ) (h : RankedHistory n) :=
  (Fintype.card (RankedHistory n) : ℝ)⁻¹ * ∑ g, tailW s x A t (splice t h g)

private lemma tail_step (s : ι → LineagePair n) (x : ℝ) (A : State ι d)
    {t : ℕ} (ht : t < n - 1) (h g : RankedHistory n) :
    tailW s x A t (splice t h g) =
      weight s x h A (stepK t ht) * tailW s x A (t + 1) (splice t h g) := by
  let k := stepK t ht
  have hk : k.val = n - t := rfl
  have he : blocksAfter (splice t h g) (n - k.val) = blocksAfter h (n - k.val) :=
    blocksAfter_congr fun i hi => by simp [splice, show i.val < t by omega]
  have hw : weight s x (splice t h g) A k = weight s x h A k := by
    simp [weight, cost, depth, pairPath, branchBlock, he]
  unfold tailW
  rw [← mul_prod_erase _ _ (mem_univ k), ← mul_prod_erase _ (fun j =>
    if t + 1 ≤ n - j.val then weight s x (splice t h g) A j else 1) (mem_univ k)]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), one_mul, hw]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have hjk : j.val ≠ k.val := fun e => (mem_erase.mp hj).1 (Subtype.ext e)
  have := (mem_Icc.mp j.property).2
  split_ifs <;> first | rfl | omega

private lemma coeff_step (s : ι → LineagePair n) {x : ℝ} (hx : 0 < x) (A : State ι d)
    {t : ℕ} (ht : t < n - 1) (h : RankedHistory n) :
    (rateAfter n t + x * cost s h A (stepK t ht)) * coeff s x A t h =
      ∑ p, coeff s x A (t + 1) (Function.update h ⟨t, ht⟩ p) := by
  let j : Fin (n - 1) := ⟨t, ht⟩
  let F := fun g => tailW s x A (t + 1) (splice t h g)
  have he (g : RankedHistory n) (p : LineagePair (n - t)) :
      splice (t + 1) (Function.update h ⟨t, ht⟩ p) g =
        splice t h (Function.update g ⟨t, ht⟩ p) := by
    funext i
    by_cases hi : i = (⟨t, ht⟩ : Fin (n - 1))
    · subst i; simp [splice]
    · have : i.val ≠ t := fun e => hi (Fin.ext e)
      simp only [splice, Function.update_of_ne hi]
      split_ifs <;> first | rfl | omega
  have hc : 0 ≤ cost s h A (stepK t ht) := by unfold cost; positivity
  have hr := rateAfter_pos ht
  have hp := add_pos_of_pos_of_nonneg hr (mul_nonneg hx.le hc)
  unfold coeff
  simp_rw [tail_step s x A ht h, he]
  rw [← mul_sum, ← mul_sum, sum_comm (s := univ) (t := univ)
    (f := fun p g => F (Function.update g j p)), ← sum_mul_card_eq_sum_update F j]
  change _ * (_ *
    (rateAfter n t / (rateAfter n t + x * cost s h A (stepK t ht)) * ∑ g, F g)) =
      _ * (_ * rateAfter n t)
  field_simp

private abbrev Obs (n : ℕ) (ι : Type) (d : ℕ) :=
  ℕ → RankedHistory n → State ι d → ℝ

-- Each possible merger has rate one. Each branch and grid interval has cut rate x.
-- A cut removes flags on all paths crossing that branch.
private def drift (s : ι → LineagePair n) (x : ℝ) (V : Obs n ι d)
    {t : ℕ} (ht : t < n - 1) (h : RankedHistory n) (S : State ι d) :=
  (∑ p, (V (t + 1) (Function.update h ⟨t, ht⟩ p) S - V t h S)) +
    x * ∑ j : Fin (n - t), ∑ a : Flag d,
      (V t h (cut s h ⟨stepK t ht, j⟩ a S) - V t h S)

open scoped Classical in
private def mon (s : ι → LineagePair n) (x : ℝ) (A : State ι d) : Obs n ι d :=
  fun t h S => if A ≤ S then coeff s x A t h else 0

private lemma drift_mon (s : ι → LineagePair n) {x : ℝ} (hx : 0 < x) (A S : State ι d)
    {t : ℕ} (ht : t < n - 1) (h : RankedHistory n) :
    drift s x (mon s x A) ht h S = 0 := by
  classical
  have H := cut_cost s h (stepK t ht) A S (coeff s x A t h)
  unfold drift
  unfold mon
  rw [sum_sub_distrib, sum_const, card_univ, card_lineagePair, nsmul_eq_mul]
  have H' := congrArg Neg.neg H
  simp only [← sum_neg_distrib, neg_sub] at H'
  erw [H']
  by_cases hs : A ≤ S
  · simp only [ite_eq_left hs, ← coeff_step s hx A ht h, Fin.val_mk, rateAfter]
    ring
  · simp [hs]

omit [Fintype ι] in
private lemma drift_sum {α : Type} (B : Finset α) (s : ι → LineagePair n) (x : ℝ)
    (V : α → Obs n ι d) {t : ℕ} (ht : t < n - 1) (h : RankedHistory n) (S : State ι d) :
    drift s x (fun u g T => ∑ i ∈ B, V i u g T) ht h S =
      ∑ i ∈ B, drift s x (V i) ht h S := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [drift]
  | @insert i B hi ih =>
    simp only [sum_insert hi, ← ih]
    unfold drift
    simp only [add_sub_add_comm (V i _ _ _) (∑ j ∈ B, V j _ _ _), sum_add_distrib]
    ring

omit [Fintype ι] in
private lemma drift_smul (s : ι → LineagePair n) (x c : ℝ) (V : Obs n ι d)
    {t : ℕ} (ht : t < n - 1) (h : RankedHistory n) (S : State ι d) :
    drift s x (fun u g T => c * V u g T) ht h S = c * drift s x V ht h S := by
  unfold drift
  simp only [← mul_sub, ← mul_sum]
  ring

omit [Fintype ι] in
private lemma compare [Finite ι] (s : ι → LineagePair n) {x : ℝ} (hx : 0 < x) (V U : Obs n ι d)
    (he : ∀ h S, V (n - 1) h S ≤ U (n - 1) h S)
    (hd : ∀ t (ht : t < n - 1) h S, drift s x U ht h S ≤ drift s x V ht h S)
    (t : ℕ) (ht : t ≤ n - 1) (h : RankedHistory n) (S : State ι d) : V t h S ≤ U t h S := by
  classical
  let instLocalAuto1 := Fintype.ofFinite ι
  induction ht using Nat.decreasingInduction generalizing h S with
  | self => exact he h S
  | @of_succ t ht ih =>
    obtain ⟨T, _, hT⟩ := exists_max_image univ (fun T => V t h T - U t h T)
      ⟨S, mem_univ _⟩
    by_contra! hn
    have hpos := lt_of_lt_of_le (sub_pos.mpr hn) (hT S (mem_univ _))
    apply (hd t ht h T).not_gt
    unfold drift
    refine add_lt_add_of_lt_of_le (sum_lt_sum_of_nonempty ?_ ?_)
      (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => sum_le_sum fun a _ => ?_) hx.le)
    · let i : Fin (n - 1) := ⟨t, ht⟩
      exact ⟨h i, mem_univ _⟩
    · intro p _
      linarith [ih (Function.update h ⟨t, ht⟩ p) T]
    · linarith [hT (cut s h ⟨stepK t ht, j⟩ a T) (mem_univ _)]

-- The comparison principle turns a nonpositive drift and a terminal bound into
-- an expectation bound under the original law of the marked tree.
omit [Fintype ι] in
private lemma barrier [Finite ι] (s : ι → LineagePair n) {N δ : ℝ} (hN : 0 < N) (hδ : 0 < δ)
    (V : Obs n ι d)
    (hd : ∀ t (ht : t < n - 1) h S, drift s (δ * N) V ht h S ≤ 0)
    (F : State ι d → ℝ) (he : ∀ h S, F S ≤ V (n - 1) h S) (h : RankedHistory n) :
    (∫ ω, F (readGrid s N δ ω) ∂law n) ≤ V 0 h ⊤ := by
  classical
  let instLocalAuto2 := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := expansion F
  let U : Obs n ι d := fun t g S => ∑ A, c A * mon s (δ * N) A t g S
  have hu (g : RankedHistory n) (S : State ι d) : U (n - 1) g S ≤ V (n - 1) g S := by
    have hw (A : State ι d) (g : RankedHistory n) : tailW s (δ * N) A (n - 1) g = 1 := by
      refine prod_eq_one fun k _ => ite_eq_right ?_
      have := mem_Icc.mp k.property
      omega
    refine le_trans (le_of_eq ?_) (he g S)
    rw [hc]
    have hn : (Fintype.card (RankedHistory n) : ℝ) ≠ 0 := by positivity
    simp only [U, mon, coeff, hw, sum_const, card_univ, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hn]
  have hz (t : ℕ) (ht : t < n - 1) (g : RankedHistory n) (S : State ι d) :
      drift s (δ * N) V ht g S ≤ drift s (δ * N) U ht g S := by
    unfold U
    rw [drift_sum _ _ _ (fun A t g S => c A * mon s (δ * N) A t g S)]
    simp only [drift_smul, drift_mon s (mul_pos hδ hN), mul_zero, sum_const_zero]
    exact hd t ht g S
  refine le_trans (le_of_eq ?_) (compare s (mul_pos hδ hN) U V hu hz 0 (Nat.zero_le _) h ⊤)
  simp_rw [hc]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun A _ => ?_
    rw [integral_const_mul]
    refine congrArg (c A * ·) ((grid_integral s A hN hδ).trans ?_)
    have hz (g : RankedHistory n) : splice 0 h g = g := by ext; simp [splice]
    simp [mon, coeff, tailW, hz]
  · intro A _
    apply Integrable.const_mul
    convert (integrable_const (μ := law n) (1 : ℝ)).indicator (grid_meas s N δ A) using 1
    ext
    simp [Set.indicator]

private abbrev Bits (d : ℕ) := Finset (Flag d)

-- Until a pair coalesces it has two exposed branches. The equation gen x q = win
-- balances cuts on those branches against coalescence at rate one.
private def gen (x : ℝ) (f : Bits d → ℝ) (T : Bits d) :=
  f T + 2 * x * ∑ a, (f T - f (trim a T))

private lemma gen_le {x : ℝ} (hx : 0 < x) {f g : Bits d → ℝ}
    (h : ∀ T, gen x f T ≤ gen x g T) : f ≤ g := by
  obtain ⟨T, _, ht⟩ := exists_max_image univ (fun T => f T - g T) univ_nonempty
  intro S
  by_contra! hn
  have hp := lt_of_lt_of_le (sub_pos.mpr hn) (ht S (mem_univ _))
  refine (h T).not_gt (add_lt_add_of_lt_of_le (sub_pos.mp hp)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (by positivity)))
  linarith [ht (trim a T) (mem_univ _)]

private lemma gen_solve {x : ℝ} (hx : 0 < x) (f : Bits d → ℝ) :
    ∃ q, gen x q = f := by
  let L : (Bits d → ℝ) →ₗ[ℝ] (Bits d → ℝ) :=
    { toFun := gen x
      map_add' := by
        intro g h
        ext T
        simp only [gen, Pi.add_apply, add_sub_add_comm (g T) (h T), sum_add_distrib]
        ring
      map_smul' := by
        intro r g
        ext T
        simp only [gen, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, ← mul_sum]
        ring }
  have hi : Function.Injective L := fun _ _ h =>
    le_antisymm (gen_le hx (fun T => le_of_eq (congrFun h T)))
      (gen_le hx (fun T => ge_of_eq (congrFun h T)))
  exact (LinearMap.injective_iff_surjective.mp hi) f

private def win (T : Bits d) : ℝ :=
  if ∀ k : Fin d, (false, k) ∈ T ∨ (true, k.rev) ∈ T then 1 else 0

private lemma win_binary (T : Bits d) : win T = 0 ∨ win T = 1 := by
  unfold win
  split <;> simp

private lemma win_mono (T : Bits d) (a : Flag d) : win (trim a T) ≤ win T := by
  unfold win
  split
  · rename_i h
    rw [ite_eq_left (fun k => (h k).imp (fun e => (mem_filter.mp e).1)
      (fun e => (mem_filter.mp e).1))]
  · split <;> norm_num

private lemma gen_flag (x : ℝ) (a : Flag d) (p : ℝ) (T : Bits d) :
    gen x (fun S => if a ∈ S then p else 0) T =
      if a ∈ T then (1 + 2 * x * (a.2.val + 1)) * p else 0 := by
  by_cases h : a ∈ T
  · have he (b : Flag d) :
        p - (if a ∈ trim b T then p else 0) =
          if a.1 = b.1 then (if b.2.val < a.2.val + 1 then p else 0) else 0 := by
      by_cases hf : a.1 = b.1
      · simp only [trim, mem_filter, h, true_and, ← hf, forall_const, ite_true, Fin.lt_def]
        split <;> split <;> first | omega | ring
      · simp [trim, h, hf, Ne.symm hf]
    simp only [gen, ite_eq_left h, he, Fintype.sum_prod_type]
    simp only [← ite_sum_zero, ← sum_filter, sum_const,
      card_lt_fin _ a.2.isLt, nsmul_eq_mul]
    rw [show univ.filter (fun b : Bool => a.1 = b) = {a.1} by ext; simp [eq_comm]]
    simp; ring
  · simp [gen, trim, h]

private structure Forecast (d : ℕ) (x p : ℝ) where
  q : Bits d → ℝ
  eqn : gen x q = win
  lo : ∀ S, 0 ≤ q S
  hi : ∀ S, q S ≤ p
  drop : ∀ S a, q (trim a S) ≤ q S

private lemma forecast (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Nonempty (Forecast (2 * m + 1) x (2 / (1 + 2 * x * (m + 1)))) := by
  obtain ⟨q, hq⟩ := gen_solve hx (win (d := 2 * m + 1))
  refine ⟨⟨q, hq, ?_, ?_, ?_⟩⟩
  · exact gen_le hx (f := fun _ => 0) (g := q) fun S => by
      rw [hq]; simp [gen, win]; split <;> norm_num
  · let k : Fin (2 * m + 1) := ⟨m, by omega⟩
    have hk : k.rev = k := by ext; simp [k, Fin.rev]; omega
    let p := (1 + 2 * x * (m + 1))⁻¹
    let f (b : Bool) := fun S : Bits (2 * m + 1) => if (b, k) ∈ S then p else 0
    have hf (S : Bits (2 * m + 1)) (b : Bool) :
        gen x (f b) S = if (b, k) ∈ S then 1 else 0 := by
      unfold f
      rw [gen_flag]
      simp [p, k, mul_inv_cancel₀ (by positivity : 1 + 2 * x * (m + 1) ≠ 0)]
    have hu : q ≤ fun S => f false S + f true S := by
      apply gen_le hx
      intro S
      rw [hq, show gen x (fun S => f false S + f true S) S =
        gen x (f false) S + gen x (f true) S by
          simp only [gen, add_sub_add_comm (f false S) (f true S), sum_add_distrib]; ring,
        hf, hf]
      unfold win
      split
      · rename_i h
        have H := h k
        rw [hk] at H
        split_ifs <;> norm_num; tauto
      · split <;> split <;> norm_num
    intro S
    refine (hu S).trans ?_
    have hp : 0 ≤ p := by unfold p; positivity
    change f false S + f true S ≤ _
    rw [div_eq_mul_inv, two_mul]
    unfold f; split_ifs <;> linarith
  · intro S a
    suffices (fun T => q (trim a T)) ≤ q from this S
    apply gen_le hx
    intro T
    have he (b : Flag (2 * m + 1)) : trim a (trim b T) = trim b (trim a T) := by
      ext; simp only [trim, mem_filter]; tauto
    rw [hq]
    simpa only [gen, he] using (show gen x q (trim a T) ≤ win T by rw [hq]; exact win_mono T a)

private def loc (h : RankedHistory n) (t : ℕ) : Fin n → ℕ :=
  if ht : t ≤ n - 1 then (blocksAfter_spec h ht).2.choose else fun i => i

private lemma loc_spec (h : RankedHistory n) {t : ℕ} (ht : t ≤ n - 1) :
    IsBlockPartition (blocksAfter h t) (loc h t) := by
  rw [loc, dite_eq_left ht]
  exact (blocksAfter_spec h ht).2.choose_spec

private lemma loc_unique {l : List (Finset (Fin n))} {f g : Fin n → ℕ}
    (hf : IsBlockPartition l f) (hg : IsBlockPartition l g) : f = g :=
  funext fun a => ((hg a).2 _ (hf a).1).mp (((hf a).2 _ (hf a).1).mpr rfl)

private def sites (h : RankedHistory n) (t : ℕ) (s : LineagePair n) := s.val.image (loc h t)

private lemma sites_zero (h : RankedHistory n) (s : LineagePair n) :
    sites h 0 s = s.val.map Fin.valEmbedding := by
  have he : loc h 0 = Fin.val := by
    apply loc_unique (loc_spec h (Nat.zero_le _))
    intro a
    simp [blocksAfter, Fin.ext_iff, eq_comm]
  simp [sites, he, map_eq_image]

private lemma sites_apart (h : RankedHistory n) {t : ℕ} (ht : t ≤ n - 1)
    (s : LineagePair n) : PairApart h s.val t ↔ #(sites h t s) = 2 := by
  obtain ⟨a, b, _, he⟩ := card_eq_two.mp s.property
  rw [he, pairApart_iff (loc_spec h ht)]
  simp only [sites, he, image_insert, image_singleton]
  by_cases e : loc h t a = loc h t b <;> simp [e]

private abbrev nextH (h : RankedHistory n) {t : ℕ} (ht : t < n - 1)
    (u : LineagePair (n - t)) := Function.update h ⟨t, ht⟩ u

private lemma sites_step (h : RankedHistory n) {t : ℕ} (ht : t < n - 1)
    (u : LineagePair (n - t)) (s : LineagePair n) :
    sites (nextH h ht u) (t + 1) s = (sites h t s).image (mergeIdx (pairLo u) (pairHi u)) := by
  have he : blocksAfter (nextH h ht u) t = blocksAfter h t :=
    blocksAfter_congr fun j hj => Function.update_of_ne (fun e => by simp [e] at hj) _ _
  have hl : loc (nextH h ht u) (t + 1) = mergeIdx (pairLo u) (pairHi u) ∘ loc h t := by
    apply loc_unique (loc_spec _ ht)
    rw [blocksAfter_succ _ ht, he]
    simp only [nextH, Function.update_self]
    obtain ⟨h₁, h₂⟩ := pairLo_lt_pairHi u
    exact isBlockPartition_mergeBlocks (loc_spec h ht.le) h₁
      (by rw [(blocksAfter_spec h ht.le).1]; exact h₂)
  rw [sites, hl, sites, image_image]

private def joinSet {k : ℕ} (u : LineagePair k) := u.val.map Fin.valEmbedding

private lemma shrink {k : ℕ} (u : LineagePair k) (A : Finset ℕ) :
    let B := A.image (mergeIdx (pairLo u) (pairHi u))
    #A ≤ #B + 1 ∧ (#B ≠ #A → joinSet u ⊆ A) := by
  have hl := (pairLo_lt_pairHi u).1
  have E (a b : ℕ) (hne : a ≠ b)
      (he : mergeIdx (pairLo u) (pairHi u) a = mergeIdx (pairLo u) (pairHi u) b) :
      (a = pairLo u ∧ b = pairHi u) ∨ (a = pairHi u ∧ b = pairLo u) := by
    unfold mergeIdx at he
    split_ifs at he <;> omega
  constructor
  · have hi : Set.InjOn (mergeIdx (pairLo u) (pairHi u)) ↑(A.erase (pairHi u)) := by
      intro a ha b hb he
      have := (mem_erase.mp ha).1
      have := (mem_erase.mp hb).1
      by_contra hn
      rcases E a b hn he with h | h <;> omega
    have hc := card_le_card (image_mono (f := mergeIdx (pairLo u) (pairHi u))
      (erase_subset (pairHi u) A))
    rw [card_image_iff.mpr hi, card_erase_eq_ite] at hc
    split at hc <;> omega
  · intro hn
    have hi := mt card_image_iff.mpr hn
    unfold Set.InjOn at hi
    push Not at hi
    obtain ⟨a, ha, b, hb, he, hne⟩ := hi
    have heq : joinSet u = {pairLo u, pairHi u} := by
      obtain ⟨c, d, _, _, _, hu, hc, hd⟩ := pairLo_pairHi_spec u
      rw [joinSet, hu, hc, hd]
      rcases le_total c d with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, pair_comm]
    rw [heq]
    rcases E a b hne he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all only [
      insert_subset_iff, singleton_subset_iff, mem_coe, and_self]

private lemma count_join {k : ℕ} (A : Finset ℕ) (h : #A ≤ 4) :
    #{u : LineagePair k | joinSet u ⊆ A} ≤ 6 := by
  refine (card_le_card_of_injOn (joinSet (k := k)) (t := powersetCard 2 A) ?_ ?_).trans ?_
  · intro u hu
    exact mem_powersetCard.mpr ⟨(mem_filter.mp hu).2, (card_map ..).trans u.property⟩
  · exact fun _ _ _ _ he => Subtype.ext (map_injective Fin.valEmbedding he)
  · rw [card_powersetCard]
    exact (Nat.choose_le_choose 2 h).trans (by decide)

private lemma on_path (h : RankedHistory n) {t : ℕ} (ht : t < n - 1)
    (s : LineagePair n) (j : Fin (n - t))
    (hj : (⟨stepK t ht, j⟩ : KingmanBranch n) ∈ pairPath h s.val) :
    j.val ∈ sites h t s := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < #(s.val ∩ branchBlock h ⟨stepK t ht, j⟩) by
    rw [(mem_filter.mp hj).2]; decide)
  obtain ⟨hs, hb⟩ := mem_inter.mp ha
  have hl : j.val < (blocksAfter h t).length := by
    rw [(blocksAfter_spec h ht.le).1]; exact j.isLt
  simp only [branchBlock, stepK, Nat.sub_sub_self (show t ≤ n by omega),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some] at hb
  exact mem_image.mpr ⟨a, hs, (((loc_spec h ht.le) a).2 _ hl).mp hb |>.symm⟩

private lemma apart_mono (h : RankedHistory n) {t : ℕ} (ht : t < n - 1)
    (s : LineagePair n) (u : LineagePair (n - t))
    (ha : PairApart (nextH h ht u) s.val (t + 1)) : PairApart h s.val t := by
  obtain ⟨a, b, _, he⟩ := card_eq_two.mp s.property
  rw [he, pairApart_update_succ_iff ht (loc_spec h ht.le)] at ha
  rw [he, pairApart_iff (loc_spec h ht.le)]
  exact (not_or.mp ha).1

variable {x p : ℝ}
private def predHit (s : ι → LineagePair n) (Q : Forecast d x p) (i : ι) : Obs n ι d :=
  fun t h S => if PairApart h (s i).val t then Q.q (S i) else win (S i)

omit [Fintype ι] in
private lemma cut_sum (s : ι → LineagePair n) (Q : Forecast d x p) (i : ι)
    {t : ℕ} (ht : t < n - 1) (h : RankedHistory n) (S : State ι d)
    (hi : PairApart h (s i).val t) :
    x * ∑ j : Fin (n - t), ∑ a : Flag d,
      (Q.q (S i) - Q.q (cut s h ⟨stepK t ht, j⟩ a S i)) = win (S i) - Q.q (S i) := by
  let k := stepK t ht
  have hc : #{j : Fin (n - t) | (⟨k, j⟩ : KingmanBranch n) ∈ pairPath h (s i).val} = 2 := by
    obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (s i).property
    have H := card_pairPath_epoch h hab k
    rw [← he, show n - k.val = t by dsimp [k, stepK]; omega, ite_eq_left hi] at H
    simpa only [pairPath, mem_filter, mem_univ, true_and] using H
  have E := congrFun Q.eqn (S i)
  unfold gen at E
  rw [← E, add_sub_cancel_left]
  have he (j : Fin (n - t)) :
      (∑ a : Flag d, (Q.q (S i) - Q.q (cut s h ⟨k, j⟩ a S i))) =
        if (⟨k, j⟩ : KingmanBranch n) ∈ pairPath h (s i).val then
          ∑ a, (Q.q (S i) - Q.q (trim a (S i))) else 0 := by
    split <;> rename_i hj <;> simp [cut, hj]
  simp only [k] at he hc
  simp_rw [he]
  rw [← sum_filter, sum_const, hc, nsmul_eq_mul]
  push_cast
  ring

omit [Fintype ι] in
private lemma no_cut (s : ι → LineagePair n) (i : ι) {t : ℕ} (ht : t < n - 1)
    (h : RankedHistory n) (hi : ¬ PairApart h (s i).val t) (S : State ι d)
    (j : Fin (n - t)) (a : Flag d) : cut s h ⟨stepK t ht, j⟩ a S i = S i := by
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (s i).property
  have H := card_pairPath_epoch h hab (stepK t ht)
  rw [← he, show n - (stepK t ht).val = t by dsimp [stepK]; omega, ite_eq_right hi] at H
  rw [cut, ite_eq_right]
  intro hj
  exact notMem_empty j (card_eq_zero.mp H ▸ mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2⟩)

omit [Fintype ι] in
private lemma drift_pred (s : ι → LineagePair n) (Q : Forecast d x p) (i : ι)
    {t : ℕ} (ht : t < n - 1) (h : RankedHistory n) (S : State ι d) :
    drift s x (predHit s Q i) ht h S = 0 := by
  by_cases hi : PairApart h (s i).val t
  · have H := cut_sum s Q i ht h S hi
    have hc :
        (#{u : LineagePair (n - t) | PairApart (nextH h ht u) (s i).val (t + 1)} : ℝ) =
          rateAfter n t - 1 := by
      obtain ⟨a, b, _, he⟩ := card_eq_two.mp (s i).property
      rw [he] at hi ⊢
      exact card_update_pairApart_succ ht h hi
    unfold drift predHit
    simp only [ite_eq_left hi]
    rw [sum_sub_distrib]
    have he (u : LineagePair (n - t)) :
        (if PairApart (nextH h ht u) (s i).val (t + 1) then Q.q (S i) else win (S i)) =
        (if PairApart (nextH h ht u) (s i).val (t + 1) then Q.q (S i) - win (S i) else 0)
          + win (S i) := by split <;> ring
    simp_rw [he]
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, hc]
    simp only [sum_const, card_univ, card_lineagePair, nsmul_eq_mul, rateAfter]
    simp_rw [sum_sub_distrib] at H ⊢
    linarith
  · have hn (u : LineagePair (n - t)) := mt (apart_mono h ht (s i) u) hi
    simp [drift, predHit, hi, hn, no_cut s i ht h hi]

-- For two active pairs, r counts the distinct lineages occupied by their endpoints.
-- With four lineages no cut affects both pairs. With three, a cut can affect both,
-- but a common merger requires a further reduction to two. Each reduction costs
-- one power of the upper bound p for the detection probability.
private def penalty (p : ℝ) (r : ℕ) :=
  if r = 2 then 32 else if r = 3 then 512 * p else 8192 * p ^ 2

private def mergeCost (p : ℝ) (r : ℕ) :=
  if r = 2 then 1 else if r = 3 then 32 * p else 512 * p ^ 2

private def reserve (s : ι → LineagePair n) (Q : Forecast d x p) (i j : ι) : Obs n ι d :=
  fun t h S => if PairApart h (s i).val t ∧ PairApart h (s j).val t then
    penalty p #(sites h t (s i) ∪ sites h t (s j)) * Q.q (S i) else 0

omit [Fintype ι] in
private lemma merge_bound (s : ι → LineagePair n) (Q : Forecast d x p) (i j : ι)
    (hx : 0 ≤ x) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) {t : ℕ} (ht : t < n - 1) (h : RankedHistory n)
    (S : State ι d) (hi : PairApart h (s i).val t) (hj : PairApart h (s j).val t)
    (u : LineagePair (n - t)) :
    let A := sites h t (s i) ∪ sites h t (s j)
    let g := nextH h ht u
    reserve s Q i j (t + 1) g S - reserve s Q i j t h S +
      |predHit s Q i (t + 1) g S - predHit s Q i t h S| *
      |predHit s Q j (t + 1) g S - predHit s Q j t h S| ≤
      if joinSet u ⊆ A then mergeCost p #A * win (S i) else 0 := by
  intro A g
  let B := sites g (t + 1) (s i) ∪ sites g (t + 1) (s j)
  have hi2 := (sites_apart h ht.le _).mp hi
  have hj2 := (sites_apart h ht.le _).mp hj
  have hiA : sites h t (s i) ⊆ A := subset_union_left
  have hjA : sites h t (s j) ⊆ A := subset_union_right
  have hl : 2 ≤ #A := hi2 ▸ card_le_card hiA
  have hu : #A ≤ 4 := (card_union_le ..).trans (by rw [hi2, hj2])
  have hw := win_binary (S i)
  have hq : Q.q (S i) ≤ p * win (S i) := by
    rcases hw with he | he
    · have E := congrFun Q.eqn (S i)
      unfold gen at E
      have H := mul_nonneg (show 0 ≤ 2 * x by positivity)
        (sum_nonneg (s := univ) fun a _ => sub_nonneg.mpr (Q.drop (S i) a))
      rw [he, mul_zero]; linarith
    · rw [he, mul_one]; exact Q.hi _
  have hw0 : 0 ≤ win (S i) := by rcases hw with he | he <;> simp [he]
  have hu0 : 0 ≤ mergeCost p #A * win (S i) := by unfold mergeCost; split_ifs <;> positivity
  have hf0 : 0 ≤ penalty p #A * Q.q (S i) := by
    have := Q.lo (S i); unfold penalty; split_ifs <;> positivity
  have hsub (r : ι) (hr : #(sites h t (s r)) = 2)
      (hn : ¬ PairApart g (s r).val (t + 1)) : sites h t (s r) = joinSet u := by
    rw [sites_apart g ht, sites_step h ht, ← hr] at hn
    exact (eq_of_subset_of_card_le ((shrink u _).2 hn)
      (by rw [hr, joinSet, card_map, u.property])).symm
  simp only [reserve, predHit, hi, hj, and_self, ite_true]
  by_cases ai : PairApart g (s i).val (t + 1)
  · by_cases aj : PairApart g (s j).val (t + 1)
    · simp only [ai, aj, and_self, ite_true, sub_self, abs_zero, zero_mul, add_zero]
      change penalty p #B * _ - penalty p #A * _ ≤ _
      have hs : #A ≤ #B + 1 ∧ (#B ≠ #A → joinSet u ⊆ A) := by
        unfold B g
        rw [sites_step, sites_step, ← image_union]
        exact shrink u A
      by_cases he : #B = #A
      · rw [he, sub_self]; split <;> first | exact hu0 | exact le_rfl
      rw [ite_eq_left (hs.2 he)]
      refine (sub_le_self _ hf0).trans ?_
      have hb : 2 ≤ #B := ((sites_apart g ht _).mp ai).symm.le.trans
        (card_le_card (subset_union_left (s₂ := sites g (t + 1) (s j))))
      have hb' : #B ≤ #A := by
        unfold B g; rw [sites_step, sites_step, ← image_union]; exact card_image_le
      have h1 := hs.1
      interval_cases #A
      · omega
      · rw [show #B = 2 by omega]; simp [penalty, mergeCost]; linarith
      · rw [show #B = 3 by omega]; simp [penalty, mergeCost]
        linarith [mul_le_mul_of_nonneg_left hq hp]
    · simp only [ai, aj, and_false, ite_false, ite_true, sub_self, abs_zero, zero_mul, add_zero]
      exact (sub_nonpos.mpr hf0).trans (by split <;> first | exact hu0 | exact le_rfl)
  · simp only [ai, false_and, ite_false]
    rw [ite_eq_left ((hsub i hi2 ai) ▸ hiA : joinSet u ⊆ A)]
    by_cases aj : PairApart g (s j).val (t + 1)
    · simp only [aj, ite_true, sub_self, abs_zero, mul_zero, add_zero]
      exact (sub_nonpos.mpr hf0).trans hu0
    have ha : #A = 2 := by
      unfold A; rw [hsub i hi2 ai, hsub j hj2 aj, union_idempotent, joinSet, card_map, u.property]
    rw [ite_eq_right aj, ha, mergeCost, ite_eq_left rfl, one_mul]
    rw [ha] at hf0
    refine (add_le_of_nonpos_left (sub_nonpos.mpr hf0)).trans ?_
    have h₁ : |win (S i) - Q.q (S i)| ≤ win (S i) :=
      abs_le.mpr (by
        rcases hw with he | he <;> rw [he] at hq ⊢ <;>
          simp at hq <;> constructor <;> linarith [Q.lo (S i), Q.hi (S i)])
    have h₂ : |win (S j) - Q.q (S j)| ≤ 1 := abs_le.mpr (by
      rcases win_binary (S j) with he | he <;> constructor <;> linarith [Q.lo (S j), Q.hi (S j)])
    exact (mul_le_mul h₁ h₂ (abs_nonneg _) hw0).trans (by rw [mul_one])

private def total (s : ι → LineagePair n) (x : ℝ) (V : Obs n ι d)
    {t : ℕ} (ht : t < n - 1) (h : RankedHistory n) (S : State ι d) :=
  (∑ u, V (t + 1) (nextH h ht u) S) +
    x * ∑ j : Fin (n - t), ∑ a : Flag d, V t h (cut s h ⟨stepK t ht, j⟩ a S)

private def delta (V : Obs n ι d) (t : ℕ) (h : RankedHistory n) (S : State ι d) : Obs n ι d :=
  fun v g T => V v g T - V t h S

-- The decrease in the reserve covers the product of the absolute changes in the
-- two predictions, summed over all possible mergers and cuts with their rates.
omit [Fintype ι] in
private lemma drift_reserve (s : ι → LineagePair n) (Q : Forecast d x p) (i j : ι)
    (hx : 0 ≤ x) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) {t : ℕ} (ht : t < n - 1)
    (h : RankedHistory n) (S : State ι d) :
    total s x (fun v g T => delta (reserve s Q i j) t h S v g T +
      |delta (predHit s Q i) t h S v g T| * |delta (predHit s Q j) t h S v g T|) ht h S ≤ 0 := by
  by_cases hi : PairApart h (s i).val t
  case neg =>
    have hn (u : LineagePair (n - t)) := mt (apart_mono h ht (s i) u) hi
    simp [total, delta, reserve, predHit, hi, hn, no_cut s i ht h hi]
  by_cases hj : PairApart h (s j).val t
  case neg =>
    have hn (u : LineagePair (n - t)) := mt (apart_mono h ht (s j) u) hj
    simp [total, delta, reserve, predHit, hj, hn, no_cut s j ht h hj]
  let A := sites h t (s i) ∪ sites h t (s j)
  let c := mergeCost p #A
  have h0 : 0 ≤ c := by unfold c mergeCost; split_ifs <;> positivity
  have hw0 : 0 ≤ win (S i) := by rcases win_binary (S i) with he | he <;> simp [he]
  have hi2 := (sites_apart h ht.le _).mp hi
  have hj2 := (sites_apart h ht.le _).mp hj
  have hu : #A ≤ 4 := (card_union_le ..).trans (by rw [hi2, hj2])
  have hm : (∑ u : LineagePair (n - t), if joinSet u ⊆ A then c * win (S i) else 0) ≤
      6 * (c * win (S i)) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_join (k := n - t) A hu)
      (by positivity)
  unfold total
  refine (add_le_add ((sum_le_sum fun u _ => merge_bound s Q i j hx hp hp' ht h S hi hj u).trans hm)
    (mul_le_mul_of_nonneg_left (c := ∑ b : Fin (n - t), ∑ a : Flag d,
      -(12 * c) * (Q.q (S i) - Q.q (cut s h ⟨stepK t ht, b⟩ a S i))) ?_ hx)).trans ?_
  · refine sum_le_sum fun b _ => sum_le_sum fun a _ => ?_
    let B : KingmanBranch n := ⟨stepK t ht, b⟩
    let D (l : ι) := Q.q (S l) - Q.q (cut s h B a S l)
    have hd (l : ι) : 0 ≤ D l := by
      unfold D cut; split
      · exact sub_nonneg.mpr (Q.drop _ _)
      · exact sub_nonneg.mpr le_rfl
    have hl : D j ≤ p := (sub_le_self _ (Q.lo _)).trans (Q.hi _)
    simp only [delta, reserve, predHit, hi, hj, and_self, ite_true, ← mul_sub]
    rw [← neg_sub (Q.q (S i)), ← neg_sub (Q.q (S j)), abs_neg, abs_neg,
      abs_of_nonneg (hd i), abs_of_nonneg (hd j)]
    change penalty p #A * -D i + D i * D j ≤ -(12 * c) * D i
    by_cases hbi : B ∈ pairPath h (s i).val
    case neg => simp [D, cut, hbi]
    have hs : D j ≤ penalty p #A - 12 * c := by
      by_cases hbj : B ∈ pairPath h (s j).val
      · have H := card_pos.mpr (show (sites h t (s i) ∩ sites h t (s j)).Nonempty from
          ⟨b.val, mem_inter.mpr ⟨on_path h ht _ b hbi, on_path h ht _ b hbj⟩⟩)
        have h3 : #A ≤ 3 := by
          have := card_union_add_card_inter (sites h t (s i)) (sites h t (s j))
          unfold A; omega
        have h2 : 2 ≤ #A := hi2 ▸ card_le_card subset_union_left
        unfold penalty c mergeCost; split_ifs <;> first | omega | linarith
      · have hz : D j = 0 := by simp [D, cut, hbj]
        unfold penalty c mergeCost; split_ifs <;> nlinarith
    linarith [mul_le_mul_of_nonneg_left hs (hd i)]
  · simp_rw [← mul_sum]
    rw [mul_left_comm x, cut_sum s Q i ht h S hi]
    have H : Q.q (S i) ≤ win (S i) / 2 := by
      rcases win_binary (S i) with he | he
      · have E := congrFun Q.eqn (S i)
        unfold gen at E
        have := mul_nonneg (show 0 ≤ 2 * x by positivity)
          (sum_nonneg (s := univ) fun a _ => sub_nonneg.mpr (Q.drop (S i) a))
        linarith
      · linarith [Q.hi (S i)]
    linarith [mul_le_mul_of_nonneg_left H h0]

private def factor (z : ℂ) (a : ℝ) := 1 + z * a

private lemma contraction {z : ℂ} (hz : ‖1 + z‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ‖factor z a‖ ≤ 1 := by
  rw [show factor z a = ↑(1 - a : ℝ) + (1 + z) * a by unfold factor; push_cast; ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr ha')]
  linarith [mul_le_mul_of_nonneg_right hz ha]

omit [Fintype ι] in
private lemma prod_diff (A : Finset ι) (f g : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1)
    (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖∏ i ∈ A, f i - ∏ i ∈ A, g i‖ ≤ ∑ i ∈ A, ‖f i - g i‖ := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi,
      show f i * ∏ j ∈ A, f j - g i * ∏ j ∈ A, g j =
        (f i - g i) * ∏ j ∈ A, f j + g i * (∏ j ∈ A, f j - ∏ j ∈ A, g j) by ring]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_prod]
      exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀
        (fun _ _ => norm_nonneg _) fun _ _ => hf _)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hg _)).trans ih

-- Products of contractions have a first-order expansion with a remainder bounded
-- by the sum over distinct pairs of coordinates. Each factor is affine.
private lemma linearize [DecidableEq ι] (A : Finset ι) (z : ι → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i‖ ≤ r) (a : ι → ℝ) (ha : ∀ i, ‖factor (z i) (a i)‖ ≤ 1) :
    ∃ c : ι → ℂ, ∀ b : ι → ℝ, (∀ i, ‖factor (z i) (b i)‖ ≤ 1) →
      ‖(∏ i ∈ A, factor (z i) (b i)) - (∏ i ∈ A, factor (z i) (a i)) -
        ∑ i ∈ A, c i * ↑(b i - a i)‖ ≤
        r ^ 2 * ∑ i ∈ A, ∑ j ∈ univ.erase i, |b i - a i| * |b j - a j| := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i A hi ih =>
    obtain ⟨c, hc⟩ := ih
    let f (v : ι → ℝ) (j : ι) := factor (z j) (v j)
    let P (v : ι → ℝ) := ∏ j ∈ A, f v j
    refine ⟨fun j => if i = j then z i * P a else f a i * c j, fun b hb => ?_⟩
    have hd (j : ι) : f b j - f a j = z j * ↑(b j - a j) := by
      unfold f factor; push_cast; ring
    have hn (j : ι) : ‖f b j - f a j‖ ≤ r * |b j - a j| := by
      rw [hd, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hz _) (abs_nonneg _)
    have hsum : ‖P b - P a‖ ≤ ∑ j ∈ univ.erase i, r * |b j - a j| :=
      (prod_diff A _ _ hb ha).trans ((sum_le_sum fun j _ => hn j).trans
        (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_erase.mpr
          ⟨fun e => hi (e ▸ hj), mem_univ _⟩) fun _ _ _ => by positivity))
    rw [prod_insert hi, prod_insert hi, sum_insert hi, sum_insert hi]
    simp only [ite_true]
    rw [sum_congr (s₁ := A) (s₂ := A) (g := fun j => f a i * (c j * ↑(b j - a j)))
      rfl (fun j hj => by rw [ite_eq_right (show i ≠ j from fun e => hi (e ▸ hj)), mul_assoc]),
      ← mul_sum, mul_add (r ^ 2)]
    let D := ∑ j ∈ A, c j * ↑(b j - a j)
    change ‖f b i * P b - f a i * P a - (z i * P a * ↑(b i - a i) + f a i * D)‖ ≤ _
    rw [show f b i * P b - f a i * P a - (z i * P a * ↑(b i - a i) + f a i * D) =
      (f b i - f a i) * (P b - P a) + f a i * (P b - P a - D) by
        linear_combination P a * hd i]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine (mul_le_mul (hn i) hsum (norm_nonneg _) (by positivity)).trans ?_
      rw [← mul_sum, ← mul_sum]; exact le_of_eq (by ring)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans (hc b hb)

omit [Fintype ι] in
private lemma total_sum {α : Type} (B : Finset α) (s : ι → LineagePair n) (x : ℝ)
    (V : α → Obs n ι d) {t : ℕ} (ht : t < n - 1) (h : RankedHistory n) (S : State ι d) :
    total s x (fun u g T => ∑ i ∈ B, V i u g T) ht h S =
      ∑ i ∈ B, total s x (V i) ht h S := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [total]
  | insert i B hi ih =>
    simp only [sum_insert hi, ← ih]
    simp only [total, sum_add_distrib]; ring

private def totalReserve [DecidableEq ι] (s : ι → LineagePair n) (Q : Forecast d x p) : Obs n ι d :=
  fun t h S => ∑ i, ∑ j ∈ univ.erase i, reserve s Q i j t h S

private def cf (z : ι → ℂ) (a : ι → ℝ) := ∏ i, factor (z i) (a i)

omit [Fintype ι] in
private lemma pred_bounds (s : ι → LineagePair n) (Q : Forecast d x p)
    (hp : p ≤ 1 / 2) (t : ℕ) (h : RankedHistory n) (S : State ι d) (i : ι) :
    0 ≤ predHit s Q i t h S ∧ predHit s Q i t h S ≤ 1 := by
  unfold predHit
  split
  · exact ⟨Q.lo _, (Q.hi _).trans (by linarith)⟩
  · rcases win_binary (S i) with e | e <;> simp [e]

private lemma cf_drift [DecidableEq ι] (s : ι → LineagePair n) (Q : Forecast d x p)
    (hx : 0 ≤ x) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (z : ι → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i‖ ≤ r) (hu : ∀ i, ‖1 + z i‖ ≤ 1)
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ u, L u ≤ ‖u‖)
    {t : ℕ} (ht : t < n - 1) (h : RankedHistory n) (S : State ι d) :
    drift s x (fun v g T => L (cf z (fun i => predHit s Q i v g T)) +
      r ^ 2 * totalReserve s Q v g T) ht h S ≤ 0 := by
  let a v g T i := predHit s Q i v g T
  have hb v g T i : ‖factor (z i) (a v g T i)‖ ≤ 1 :=
    contraction (hu i) (pred_bounds s Q hp' v g T i).1 (pred_bounds s Q hp' v g T i).2
  obtain ⟨c, hc⟩ := linearize univ z hr hz (a t h S) (hb t h S)
  let D i := delta (predHit s Q i) t h S
  let B (i j : ι) : Obs n ι d := fun v g T =>
    delta (reserve s Q i j) t h S v g T + |D i v g T| * |D j v g T|
  let U : Obs n ι d := fun v g T => ∑ i, ∑ j ∈ univ.erase i, B i j v g T
  let V : Obs n ι d := fun v g T => ∑ i, L (c i) * D i v g T
  have hU : total s x U ht h S ≤ 0 := by
    unfold U
    rw [total_sum _ _ _ (fun i v g T => ∑ j ∈ univ.erase i, B i j v g T)]
    refine sum_nonpos fun i _ => ?_
    rw [total_sum _ _ _ (B i)]
    exact sum_nonpos fun j _ => drift_reserve s Q i j hx hp hp' ht h S
  have hV : total s x V ht h S = 0 := by
    unfold V
    rw [total_sum _ _ _ (fun i v g T => L (c i) * D i v g T)]
    refine sum_eq_zero fun i _ => ?_
    simp only [D, delta, mul_sub]
    change drift s x (fun v g T => L (c i) * predHit s Q i v g T) ht h S = 0
    rw [drift_smul, drift_pred, mul_zero]
  have H v g T : L (cf z (a v g T)) + r ^ 2 * totalReserve s Q v g T -
      (L (cf z (a t h S)) + r ^ 2 * totalReserve s Q t h S) ≤ V v g T + r ^ 2 * U v g T := by
    have M := (hL _).trans (hc (a v g T) (hb v g T))
    rw [map_sub, map_sub, map_sum] at M
    have e (i : ι) : L (c i * ↑(a v g T i - a t h S i)) = L (c i) * D i v g T := by
      rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]; rfl
    simp only [e] at M
    simp only [U, B, delta, sum_add_distrib, sum_sub_distrib, totalReserve, V, cf, D, a] at M ⊢
    linarith
  have H' : total s x (fun v g T => V v g T + r ^ 2 * U v g T) ht h S ≤ 0 := by
    rw [show total s x (fun v g T => V v g T + r ^ 2 * U v g T) ht h S =
      total s x V ht h S + r ^ 2 * total s x U ht h S by
        simp only [total, sum_add_distrib, ← mul_sum]; ring, hV, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hU
  exact le_trans (add_le_add (sum_le_sum fun _ _ => H _ _ _)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => sum_le_sum fun _ _ => H _ _ _) hx)) H'

private lemma init_apart (h : RankedHistory n) (s : LineagePair n) : PairApart h s.val 0 := by
  rw [sites_apart h (Nat.zero_le _), sites_zero, card_map, s.property]

private lemma last_join (h : RankedHistory n) (s : LineagePair n) :
    ¬ PairApart h s.val (n - 1) := by
  obtain ⟨a, b, _, he⟩ := card_eq_two.mp s.property
  rw [he]
  exact not_pairApart_sub_one h (by have := a.isLt; omega) a b

private def pairError (n : ℕ) (p : ℝ) :=
  2 * n * (512 * p) + (n : ℝ) ^ 2 * (8192 * p ^ 2)

omit [Fintype ι] in
private lemma incident (s : ι → LineagePair n) (hs : Function.Injective s)
    (i : ι) (B : Finset ι) : #{j ∈ B | #((s i).val ∪ (s j).val) ≤ 3} ≤ 2 * n := by
  let F := fun u : Fin n × Fin n => ({u.1, u.2} : Finset (Fin n))
  refine (card_le_card_of_injOn (fun j => (s j).val)
    (t := ((s i).val ×ˢ univ).image F) ?_ (fun _ _ _ _ he => hs (Subtype.ext he))).trans
    (card_image_le.trans (by simp [(s i).property]))
  intro j hj
  have H := (mem_filter.mp hj).2
  have hc := card_union_add_card_inter (s i).val (s j).val
  rw [(s i).property, (s j).property] at hc
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < #((s i).val ∩ (s j).val) by omega)
  obtain ⟨hi, hj⟩ := mem_inter.mp ha
  obtain ⟨b, c, _, he⟩ := card_eq_two.mp (s j).property
  rw [he, mem_insert, mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact mem_image.mpr ⟨(a, c), mem_product.mpr ⟨hi, mem_univ _⟩, he.symm⟩
  · exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨hi, mem_univ _⟩, (pair_comm ..).trans he.symm⟩

private lemma initial_reserve [DecidableEq ι] (s : ι → LineagePair n) (hs : Function.Injective s)
    (Q : Forecast d x p) (hp : 0 ≤ p) (h : RankedHistory n) :
    totalReserve s Q 0 h ⊤ ≤ Fintype.card ι * (pairError n p * Q.q ⊤) := by
  have hcard : Fintype.card ι ≤ n ^ 2 := by
    have H := Fintype.card_le_of_injective s hs
    rw [card_lineagePair] at H
    rw [Nat.choose_two_right] at H
    rw [pow_two]
    exact H.trans ((Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)))
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  let B := univ.erase i
  let P := fun j => #((s i).val ∪ (s j).val) ≤ 3
  have hn : 0 ≤ Q.q ⊤ := Q.lo _
  calc
    _ ≤ ∑ j ∈ B, ((if P j then 512 * p else 0) + 8192 * p ^ 2) * Q.q ⊤ := by
      refine sum_le_sum fun j hj => ?_
      simp only [reserve, init_apart, and_self, ite_true, sites_zero, ← map_union,
        card_map, Pi.top_apply]
      apply mul_le_mul_of_nonneg_right _ hn
      have he : #((s i).val ∪ (s j).val) ≠ 2 := by
        intro e
        have H := eq_of_subset_of_card_le (subset_union_left (s₂ := (s j).val))
          (by rw [e, (s i).property])
        have K := eq_of_subset_of_card_le (subset_union_right (s₁ := (s i).val))
          (by rw [e, (s j).property])
        exact (mem_erase.mp hj).1 (hs (Subtype.ext (K.trans H.symm)))
      unfold penalty P
      rw [ite_eq_right he]
      split_ifs <;> first | omega | nlinarith
    _ ≤ _ := by
      rw [← sum_mul, sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul, pairError]
      apply mul_le_mul_of_nonneg_right _ hn
      exact add_le_add (mul_le_mul_of_nonneg_right
        (by exact_mod_cast incident s hs i B) (by positivity))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_univ B).trans hcard)
          (by positivity))

private def reading (s : ι → LineagePair n) (d : ℕ) (N δ : ℝ) (ω : Outcome n) (i : ι) :=
  win (readGrid (d := d) s N δ ω i)

omit [Fintype ι] in
private lemma meas_reading (s : ι → LineagePair n) (d : ℕ) (N δ : ℝ) (i : ι) :
    Measurable (fun ω => reading s d N δ ω i) := by
  unfold reading win
  apply Measurable.ite _ measurable_const measurable_const
  simp only [readGrid, mem_filter, mem_univ, true_and, Set.ofPred_forall]
  exact MeasurableSet.iInter fun k =>
    (measurableSet_le measurable_const (measurable_reach ..)).union
      (measurableSet_le measurable_const (measurable_reach ..))

omit [Fintype ι] in
private lemma grid_mean [Finite ι] (s : ι → LineagePair n) {N δ : ℝ}
    (hN : 0 < N) (hδ : 0 < δ) (Q : Forecast d (δ * N) p) (i : ι) :
    (∫ ω, reading s d N δ ω i ∂law n) = Q.q ⊤ := by
  let h : RankedHistory n := Classical.arbitrary _
  apply le_antisymm
  · simpa only [reading, predHit, init_apart, ite_true, Pi.top_apply] using
      barrier s hN hδ (predHit s Q i) (fun t ht g S => (drift_pred s Q i ht g S).le)
        (fun S => win (S i)) (fun g S => by simp [predHit, last_join]) h
  · have H := barrier s hN hδ (fun v g T => -1 * predHit s Q i v g T)
      (fun t ht g S => by rw [drift_smul, drift_pred]; simp)
      (fun S => -1 * win (S i)) (fun g S => by simp [predHit, last_join]) h
    simpa [reading, predHit, init_apart, integral_neg] using H

private lemma grid_cf (s : ι → LineagePair n) (hs : Function.Injective s)
    {N δ : ℝ} (hN : 0 < N) (hδ : 0 < δ) (Q : Forecast d (δ * N) p)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (z : ι → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i‖ ≤ r) (hu : ∀ i, ‖1 + z i‖ ≤ 1) :
    ‖(∫ ω, cf z (reading s d N δ ω) ∂law n) - cf z (fun _ => Q.q ⊤)‖ ≤
      r ^ 2 * (Fintype.card ι * (pairError n p * Q.q ⊤)) := by
  classical
  let h : RankedHistory n := Classical.arbitrary _
  let F := fun ω => cf z (reading s d N δ ω)
  have hm : Measurable F := by
    unfold F cf factor
    have := meas_reading s d N δ
    fun_prop
  have hi : Integrable F (law n) := .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    unfold F cf; rw [norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    unfold reading
    rcases win_binary (readGrid (d := d) s N δ ω i) with e | e <;> simp [factor, e, hu i])
  let y := (∫ ω, F ω ∂law n) - cf z (fun _ => Q.q ⊤)
  obtain ⟨L, hL, hy⟩ := exists_dual_vector' ℝ y
  have hl (u : ℂ) : L u ≤ ‖u‖ :=
    (le_abs_self _).trans ((L.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) hL.le))
  have H := barrier s hN hδ (fun v g T =>
    L (cf z (fun i => predHit s Q i v g T)) + r ^ 2 * totalReserve s Q v g T)
    (fun t ht g S => cf_drift s Q (by positivity) hp hp' z hr hz hu L hl ht g S)
    (fun S => L (cf z (fun i => win (S i))))
    (fun g S => by simp [totalReserve, reserve, predHit, last_join]) h
  change (∫ ω, L (F ω) ∂law n) ≤ _ at H
  rw [L.integral_comp_comm hi] at H
  simp only [predHit, init_apart, ite_true, Pi.top_apply] at H
  change ‖y‖ ≤ _
  change L y = ‖y‖ at hy
  rw [← hy]
  unfold y
  rw [map_sub]
  exact (sub_le_iff_le_add'.mpr H).trans
    (mul_le_mul_of_nonneg_left (initial_reserve s hs Q hp h) (sq_nonneg _))

-- The complementary left and right thresholds add to w. A strict miss eventually
-- fails a grid test, while equality passes every test.
private def mesh (w : ℝ) (m : ℕ) := w / (2 * ((m : ℝ) + 1))

private lemma detects_grid {l r : ENNReal} {w : ℝ} (hw : 0 < w) :
    ∀ᶠ m in atTop, (∀ k : Fin (2 * m + 1), ENNReal.ofReal ((k.val + 1 : ℝ) * mesh w m) ≤ l ∨
      ENNReal.ofReal ((k.rev.val + 1 : ℝ) * mesh w m) ≤ r) ↔ ENNReal.ofReal w ≤ l + r := by
  have hδ (m) : 0 < mesh w m := by unfold mesh; positivity
  have he (m) (k : Fin (2 * m + 1)) :
      (k.val + 1 : ℝ) * mesh w m + (k.rev.val + 1 : ℝ) * mesh w m = w := by
    have hc : (k.val : ℝ) + k.rev.val = 2 * (m : ℝ) := by
      exact_mod_cast (show k.val + k.rev.val = 2 * m by simp only [Fin.rev]; omega)
    unfold mesh
    field_simp
    linarith
  by_cases H : ENNReal.ofReal w ≤ l + r
  · refine Eventually.of_forall fun m => iff_of_true (fun k => ?_) H
    by_contra! hn
    have hg := ENNReal.add_lt_add hn.1 hn.2
    rw [← ENNReal.ofReal_add (by have := hδ m; positivity)
      (by have := hδ m; positivity), he] at hg
    exact hg.not_ge H
  have hl : l ≠ ⊤ := by intro e; simp [e] at H
  have hr : r ≠ ⊤ := by intro e; simp [e] at H
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr ⟨hl, hr⟩),
    ENNReal.toReal_add hl hr, not_le] at H
  have ht : Tendsto (mesh w) atTop (nhds 0) :=
    Tendsto.const_div_atTop (tendsto_atTop_mono (f := fun m : ℕ => (m : ℝ))
      (fun m => by linarith [(Nat.cast_nonneg (α := ℝ) m)]) tendsto_natCast_atTop_atTop) w
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < w - (l.toReal + r.toReal) by linarith))]
    with m hm
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr ⟨hl, hr⟩),
    ENNReal.toReal_add hl hr]
  refine iff_of_false (fun hf => ?_) H.not_ge
  have hpos := hδ m
  let j := ⌊l.toReal / mesh w m⌋₊
  have h₁ : (j : ℝ) * mesh w m ≤ l.toReal := (le_div_iff₀ hpos).mp (Nat.floor_le (by positivity))
  have h₂ : l.toReal < (j + 1 : ℝ) * mesh w m :=
    (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
  have h₃ : j < 2 * m + 1 := by
    have hh : (2 * (m : ℝ) + 1) * mesh w m = w - mesh w m := by
      unfold mesh; field_simp; ring
    have H' : (j : ℝ) < 2 * m + 1 := lt_of_mul_lt_mul_right
      (by linarith [ENNReal.toReal_nonneg (a := r)]) hpos.le
    exact_mod_cast H'
  let k := (⟨j, h₃⟩ : Fin (2 * m + 1))
  have hh := hf k
  rw [ENNReal.ofReal_le_iff_le_toReal hl, ENNReal.ofReal_le_iff_le_toReal hr] at hh
  have E := he m k
  change (k.val : ℝ) * mesh w m ≤ _ at h₁
  change l.toReal < (k.val + 1 : ℝ) * _ at h₂
  rcases hh with h | h <;> linarith

private def trial (s : ι → LineagePair n) (N w : ℝ) (m : ℕ) :=
  reading s (2 * m + 1) N (mesh w m)

omit [Fintype ι] in
private lemma trial_eq (s : ι → LineagePair n) (N : ℝ) {w : ℝ} (hw : 0 < w)
    (ω : Outcome n) (i : ι) :
    ∀ᶠ m in atTop, trial s N w m ω i = hit .spanning N w (s i) ω := by
  filter_upwards [detects_grid (l := reach N (s i) false ω) (r := reach N (s i) true ω) hw]
    with m hm
  unfold trial reading win hit
  split_ifs with h₁ h₂ h₃
  · rfl
  · exact (h₂ (hm.mp (by simpa [readGrid] using h₁))).elim
  · exact (h₁ (by simpa [readGrid] using hm.mpr h₃)).elim
  · rfl

private def cap (v : ℝ) := 2 / (1 + v)

private lemma row (s : ι → LineagePair n) (hs : Function.Injective s)
    {N w : ℝ} (hN : 0 < N) (hw : 0 < w) (i : ι) :
    ∃ a : ℝ, (1 + 2 * N * w)⁻¹ ≤ a ∧ a ≤ cap (N * w) ∧
      (∀ j, (∫ ω, hit .spanning N w (s j) ω ∂law n) = a) ∧
      ∀ z : ι → ℂ, ∀ r : ℝ, 0 ≤ r → (∀ j, ‖z j‖ ≤ r) → (∀ j, ‖1 + z j‖ ≤ 1) →
      cap (N * w) ≤ 1 / 2 →
      ‖(∫ ω, cf z (fun j => hit .spanning N w (s j) ω) ∂law n) - cf z (fun _ => a)‖ ≤
        r ^ 2 * (Fintype.card ι * (pairError n (cap (N * w)) * a)) := by
  have hδ m : 0 < mesh w m := by unfold mesh; positivity
  have H (m : ℕ) : Nonempty (Forecast (2 * m + 1) (mesh w m * N) (cap (N * w))) := by
    have e : cap (N * w) = 2 / (1 + 2 * (mesh w m * N) * (m + 1)) := by
      unfold cap mesh; field_simp
    rw [e]; exact forecast m (mul_pos (hδ m) hN)
  let Q m := Classical.choice (H m)
  let A m := (Q m).q ⊤
  have ht j : Tendsto A atTop (nhds (∫ ω, hit .spanning N w (s j) ω ∂law n)) := by
    have he : A = fun m => ∫ ω, trial s N w m ω j ∂law n :=
      funext fun m => (grid_mean s hN (hδ m) (Q m) j).symm
    rw [he]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun m => (meas_reading s _ _ _ j).aestronglyMeasurable) (integrable_const _)
    · exact fun m => ae_of_all _ fun ω => by unfold reading win; split <;> simp
    · exact ae_of_all _ fun ω => tendsto_nhds_of_eventually_eq (trial_eq s N hw ω j)
  let a := ∫ ω, hit .spanning N w (s i) ω ∂law n
  refine ⟨a, ?_, le_of_tendsto (ht i) (Eventually.of_forall fun m => (Q m).hi _),
    fun j => tendsto_nhds_unique (ht j) (ht i), ?_⟩
  · rw [← integral_hit_right (s i) hN hw]
    unfold a
    have hi (e : Extent) : Integrable (hit e N w (s i)) (law n) :=
      .of_bound (measurable_hit ..).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        unfold hit; split <;> simp)
    apply integral_mono (hi _) (hi _)
    intro ω
    unfold hit
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact (h₂ (le_trans h₁ le_add_self)).elim
    · norm_num
    · exact le_rfl
  · intro z r hr hz hu hp
    have hc : Tendsto (fun m => ∫ ω, cf z (trial s N w m ω) ∂law n) atTop
        (nhds (∫ ω, cf z (fun j => hit .spanning N w (s j) ω) ∂law n)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
      · intro m
        apply Measurable.aestronglyMeasurable
        unfold cf factor trial
        have := meas_reading s (2 * m + 1) N (mesh w m)
        fun_prop
      · intro m
        refine ae_of_all _ fun ω => ?_
        unfold cf; rw [norm_prod]
        refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
        unfold trial reading
        rcases win_binary (readGrid (d := 2 * m + 1) s N (mesh w m) ω j) with e | e <;>
          simp [factor, e, hu j]
      · refine ae_of_all _ fun ω => tendsto_nhds_of_eventually_eq ?_
        filter_upwards [eventually_all.mpr (trial_eq s N hw ω)] with m hm
        exact congrArg (cf z) (funext hm)
    have hf : Continuous (fun b : ℝ => cf z (fun _ => b)) := by unfold cf factor; fun_prop
    exact le_of_tendsto_of_tendsto
      (hc.sub ((hf.tendsto a).comp (ht i))).norm
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.mul (ht i))))
      (Eventually.of_forall fun m => grid_cf s hs hN (hδ m) (Q m)
        (by unfold cap; positivity) hp z hr hz hu)

open Complex (I)
private def phase (u : ℝ) := Complex.exp (↑u * I)
private def approx (a u : ℝ) : ℂ := ↑(a * u) * I - ↑(a * (1 - a) * u ^ 2 / 2 : ℝ)

private lemma approx_norm {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (u : ℝ) :
    ‖Complex.exp (approx a u)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [approx, Complex.sub_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    Complex.ofReal_re, zero_sub, neg_nonpos]
  have := sub_nonneg.mpr hb
  positivity

-- Compare one Bernoulli factor to a Gaussian with matching mean and variance.
private lemma taylor {a u R : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1 / 2) (hu : |u| ≤ R) (hr : R ≤ 1) :
    ‖factor (phase u - 1) a - Complex.exp (approx a u)‖ ≤
      a * R ^ 2 * (R * Real.exp 1 + 5 * a) := by
  have hR := (abs_nonneg u).trans hu
  have h2 : u ^ 2 ≤ R ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg u) hu 2
  have h3 : R ^ 2 ≤ R := by nlinarith
  have h4 : 0 ≤ 1 - a := by linarith
  have hv : ‖approx a u‖ ≤ 2 * a * R := by
    unfold approx
    apply (norm_sub_le _ _).trans
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha,
      abs_of_nonneg (show 0 ≤ a * (1 - a) * u ^ 2 / 2 by positivity)]
    have h5 : a * (1 - a) ≤ a := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hu ha,
      mul_le_mul h5 (h2.trans h3) (sq_nonneg u) ha, mul_nonneg ha hR]
  have hv1 := hv.trans (show 2 * a * R ≤ 1 by nlinarith)
  let E := phase u - (1 + ↑u * I - (u : ℂ) ^ 2 / 2)
  have hE : ‖E‖ ≤ R ^ 3 * Real.exp 1 := by
    have H := Complex.norm_exp_sub_sum_le_norm_mul_exp (↑u * I) 3
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at H
    refine le_trans (le_of_eq ?_) (H.trans (mul_le_mul
      (pow_le_pow_left₀ (abs_nonneg _) hu _) (Real.exp_le_exp.mpr (hu.trans hr))
      (by positivity) (by positivity)))
    unfold E phase
    norm_num [sum_range_succ, Nat.factorial, mul_pow, Complex.I_sq]
    ring_nf
  have he : factor (phase u - 1) a - Complex.exp (approx a u) =
      (↑a * E - ↑(a ^ 2 * u ^ 2 / 2 : ℝ)) -
        (Complex.exp (approx a u) - 1 - approx a u) := by
    unfold E factor approx; push_cast; ring
  rw [he]
  refine (norm_sub_le ..).trans (le_trans (add_le_add (norm_sub_le ..)
    ((Complex.norm_exp_sub_one_sub_id_le hv1).trans (pow_le_pow_left₀ (norm_nonneg _) hv 2))) ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hE ha, mul_le_mul_of_nonneg_left h2 (sq_nonneg a),
    mul_nonneg (sq_nonneg a) (sq_nonneg R)]

private lemma phase_binary (u b : ℝ) (hb : b = 0 ∨ b = 1) :
    factor (phase u - 1) b = phase (u * b) := by
  rcases hb with rfl | rfl <;> simp [factor, phase]

private def joint (s : ι → LineagePair n) (N w a : ℝ) (u : ι → ℝ) (ω : Outcome n) :=
  phase (∑ i, u i * (hit .spanning N w (s i) ω - a))

private lemma joint_error (s : ι → LineagePair n) (N w a R : ℝ) (u : ι → ℝ)
    (ha : 0 ≤ a) (hb : a ≤ 1 / 2) (hu : ∀ i, |u i| ≤ R) (hr : R ≤ 1) (hr0 : 0 ≤ R)
    (H : ∀ z : ι → ℂ, ∀ r : ℝ, 0 ≤ r → (∀ j, ‖z j‖ ≤ r) → (∀ j, ‖1 + z j‖ ≤ 1) →
      ‖(∫ ω, cf z (fun j => hit .spanning N w (s j) ω) ∂law n) - cf z (fun _ => a)‖ ≤
        r ^ 2 * (Fintype.card ι * (pairError n (cap (N * w)) * a))) :
    ‖(∫ ω, joint s N w a u ω ∂law n) -
      Complex.exp (↑(∑ i, -(a * (1 - a) * (u i) ^ 2 / 2) : ℝ))‖ ≤
        Fintype.card ι * a * R ^ 2 * (4 * pairError n (cap (N * w)) + R * Real.exp 1 + 5 * a) := by
  let z i := phase (u i) - 1
  have hz i : ‖z i‖ ≤ 2 * R := by
    have hn : ‖(u i : ℂ) * I‖ ≤ R := by simpa [norm_mul] using hu i
    exact (Complex.norm_exp_sub_one_le (hn.trans hr)).trans
      (mul_le_mul_of_nonneg_left hn (by norm_num))
  have hz' i : ‖1 + z i‖ ≤ 1 := by simp [z, phase, Complex.norm_exp_ofReal_mul_I]
  let c := phase (∑ i, -(a * u i))
  let g i := Complex.exp (approx a (u i))
  have he (ω : Outcome n) :
      joint s N w a u ω = c * cf z (fun j => hit .spanning N w (s j) ω) := by
    have he' (j : ι) : factor (z j) (hit .spanning N w (s j) ω) =
        phase (u j * hit .spanning N w (s j) ω) :=
      phase_binary _ _ (by unfold hit; split <;> simp)
    simp only [cf, he', phase, c, joint, ← Complex.exp_sum, ← Complex.exp_add,
      Complex.ofReal_sum, sum_mul]
    congr 1
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by push_cast; ring
  have hg : Complex.exp (↑(∑ i, -(a * (1 - a) * (u i) ^ 2 / 2) : ℝ)) = c * ∏ i, g i := by
    simp only [c, phase, g, ← Complex.exp_sum, ← Complex.exp_add, Complex.ofReal_sum, sum_mul]
    congr 1
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold approx; push_cast; ring
  unfold joint at he ⊢
  simp_rw [he]
  rw [integral_const_mul, hg, ← mul_sub, norm_mul, show ‖c‖ = 1 from
    Complex.norm_exp_ofReal_mul_I _, one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cf z (fun _ => a)) _).trans ?_
  refine (add_le_add (H z (2 * R) (by positivity) hz hz')
    ((prod_diff univ (fun i => factor (z i) a) g
      (fun i => contraction (hz' i) ha (by linarith))
      (fun i => approx_norm ha (by linarith) _)).trans
      (sum_le_sum fun i _ => taylor ha hb (hu i) hr))).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

private def pairs (ℓ n : ℕ) (j : Fin ℓ × LineagePair n) := blockPair j.1 j.2

private lemma pairs_inj (ℓ n : ℕ) : Function.Injective (pairs ℓ n) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ he
  have H : s.val.map (blockEmbedding i) = t.val.map (blockEmbedding j) := congrArg Subtype.val he
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < #s.val by rw [s.property]; decide)
  obtain ⟨b, _, hb⟩ := mem_map.mp (H ▸ mem_map_of_mem (blockEmbedding i) ha :
    blockEmbedding i a ∈ t.val.map (blockEmbedding j))
  have hij : j = i := congrArg Prod.fst (finProdFinEquiv.injective hb)
  subst j
  exact Prod.ext rfl (Subtype.ext (map_injective _ H))

private def blockSum {ℓ : ℕ} (n : ℕ) (N w : ℝ) (ω : Outcome (ℓ * n)) (i : Fin ℓ) :=
  normalizedCenteredSum (law (ℓ * n)) (fun s : LineagePair n =>
    hit .spanning N w (blockPair i s)) ω

private lemma meas_block (ℓ n : ℕ) (N w : ℝ) :
    Measurable (blockSum (ℓ := ℓ) n N w) := by
  unfold blockSum normalizedCenteredSum centered
  fun_prop

private lemma variance_block {ℓ : ℕ} (i : Fin ℓ) (n : ℕ) (N w a : ℝ)
    (hm : ∀ j, (∫ ω, hit .spanning N w (pairs ℓ n j) ω ∂law (ℓ * n)) = a) :
    sumVariance (law (ℓ * n)) (fun s : LineagePair n => hit .spanning N w (blockPair i s)) =
      (n.choose 2 : ℝ) * a * (1 - a) := by
  let f := fun s : LineagePair n => hit .spanning N w (blockPair i s)
  have h (s : LineagePair n) : variance (f s) (law (ℓ * n)) = a - a ^ 2 := by
    have h₂ : MemLp (f s) 2 (law (ℓ * n)) :=
      .of_bound (measurable_hit ..).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        unfold f hit; split <;> simp)
    have he : (f s) ^ 2 = f s := by
      ext ω; simp only [Pi.pow_apply, f, hit]; split <;> norm_num
    rw [variance_eq_sub h₂, he]
    change (∫ ω, f s ω ∂law (ℓ * n)) - _ = _
    rw [show (∫ ω, f s ω ∂law (ℓ * n)) = a from hm (i, s)]
  change ∑ s, variance (f s) _ = _
  simp only [h, sum_const, card_univ, card_lineagePair, nsmul_eq_mul]
  ring

private def limitCF {ℓ : ℕ} (t : Fin ℓ → ℝ) :=
  Complex.exp (↑(∑ i, -((t i) ^ 2 / 2) : ℝ))

private def rawCF {ℓ : ℕ} (n : ℕ) (N w : ℝ) (t : Fin ℓ → ℝ) :=
  ∫ ω, phase (∑ i, t i * blockSum n N w ω i) ∂law (ℓ * n)

private lemma raw_eq {ℓ : ℕ} (n : ℕ) (N w a : ℝ) (t : Fin ℓ → ℝ)
    (hm : ∀ j, (∫ ω, hit .spanning N w (pairs ℓ n j) ω ∂law (ℓ * n)) = a) :
    rawCF n N w t = ∫ ω, joint (pairs ℓ n) N w a
      (fun j => t j.1 / Real.sqrt ((n.choose 2 : ℝ) * a * (1 - a))) ω ∂law (ℓ * n) := by
  unfold rawCF joint
  refine integral_congr_ae (ae_of_all _ fun ω => congrArg phase ?_)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  unfold blockSum normalizedCenteredSum
  rw [variance_block i n N w a hm, ← mul_div_assoc, mul_sum, sum_div]
  refine sum_congr rfl fun s _ => ?_
  have h : (∫ ω, hit .spanning N w (blockPair i s) ω ∂law (ℓ * n)) = a := hm (i, s)
  simp only [centered, h, pairs]
  ring

private lemma gaussian_cf {ℓ : ℕ} (t : Fin ℓ → ℝ) :
    (∫ ω, phase (∑ i, t i * ω i) ∂(Measure.pi fun _ : Fin ℓ => gaussianReal 0 1)) =
      limitCF t := by
  let f i (y : ℝ) := phase (t i * y)
  have he (ω : Fin ℓ → ℝ) : phase (∑ i, t i * ω i) = ∏ i, f i (ω i) := by
    simp only [phase, Complex.ofReal_sum, sum_mul, Complex.exp_sum, f]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod f, limitCF, Complex.ofReal_sum, Complex.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  simpa [charFun_apply_real, phase, f] using
    (charFun_gaussianReal (μ := 0) (v := 1) (t i))

-- A deterministic upper bound on the largest frequency after standardization.
private def radius (K n v : ℝ) := K * Real.sqrt (24 * (v / n ^ 2))

private lemma scale_bound {a v K : ℝ} (hn : 2 ≤ n) (hv : 1 ≤ v)
    (hK : 0 ≤ K) (ha : (1 + 2 * v)⁻¹ ≤ a) (hb : a ≤ 1 / 2) :
    let D := Real.sqrt ((n.choose 2 : ℝ) * a * (1 - a))
    0 < D ∧ K / D ≤ radius K n v := by
  intro D
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hvp : 0 < v := by linarith
  have hap : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hcp : (n : ℝ) ^ 2 / 4 ≤ n.choose 2 := by rw [Nat.cast_choose_two]; nlinarith
  have hc : (0 : ℝ) < n.choose 2 := lt_of_lt_of_le (by positivity) hcp
  have hbp : 0 < 1 - a := by linarith
  have hd : 0 < D := by unfold D; positivity
  refine ⟨hd, ?_⟩
  rw [div_eq_mul_inv, radius]
  apply mul_le_mul_of_nonneg_left _ hK
  have hl : 1 / (3 * v) ≤ a := by
    refine (one_div_le_one_div_of_le (by positivity : 0 < 1 + 2 * v) (by linarith)).trans ?_
    rwa [one_div]
  have H : (n : ℝ) ^ 2 / (24 * v) ≤ D ^ 2 := by
    rw [show D ^ 2 = _ from Real.sq_sqrt (show 0 ≤ (n.choose 2 : ℝ) * a * (1 - a) by positivity)]
    rw [show (n : ℝ) ^ 2 / (24 * v) = (n : ℝ) ^ 2 / 4 * (1 / (3 * v)) * (1 / 2) by field_simp; ring]
    exact mul_le_mul (mul_le_mul hcp hl (by positivity) hc.le) (by linarith)
      (by norm_num) (by positivity)
  apply Real.le_sqrt_of_sq_le
  rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
  have E := mul_le_mul_of_nonneg_right H (show 0 ≤ 24 * (v / (n : ℝ) ^ 2) by positivity)
  convert E using 1 <;> field_simp

private def errorBound (ℓ n : ℕ) (K v : ℝ) :=
  2 * ℓ * K ^ 2 * (4 * pairError (ℓ * n) (cap v) + radius K n v * Real.exp 1 + 5 * cap v)

private lemma raw_bound {ℓ : ℕ} (t : Fin ℓ → ℝ) (n : ℕ) (N w K : ℝ)
    (hn : 2 ≤ n) (hN : 0 < N) (hw : 0 < w) (hv : 1 ≤ N * w)
    (hK : 0 ≤ K) (ht : ∀ i, |t i| ≤ K) (hc : cap (N * w) ≤ 1 / 2)
    (hr : radius K n (N * w) ≤ 1) :
    ‖rawCF n N w t - limitCF t‖ ≤ errorBound ℓ n K (N * w) := by
  have hp : 0 ≤ cap (N * w) := by unfold cap; positivity
  have hrad : 0 ≤ radius K n (N * w) := by unfold radius; positivity
  have hbu : 0 ≤ pairError (ℓ * n) (cap (N * w)) := by unfold pairError; positivity
  rcases isEmpty_or_nonempty (Fin ℓ) with he | hi
  · simp only [rawCF, limitCF, sum_of_isEmpty, phase, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, integral_const, probReal_univ, one_smul, sub_self, norm_zero]
    unfold errorBound
    positivity
  let j : LineagePair n := ⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, card_pair (by simp [Fin.ext_iff])⟩
  obtain ⟨a, ha, hb, hm, H⟩ := row (pairs ℓ n) (pairs_inj ..) hN hw (Classical.choice hi, j)
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb' := hb.trans hc
  have ha1 : 0 < 1 - a := by linarith
  let M : ℝ := n.choose 2
  have hm0 : 0 < M := by unfold M; exact_mod_cast Nat.choose_pos hn
  let D := Real.sqrt (M * a * (1 - a))
  have hD2 : D ^ 2 = M * a * (1 - a) := Real.sq_sqrt (by positivity)
  have hd := scale_bound hn hv hK (a := a) (by rw [← mul_assoc]; exact ha) hb'
  have hD : 0 < D := hd.1
  let R := K / D
  have hR : R ≤ radius K n (N * w) := hd.2
  let u (j : Fin ℓ × LineagePair n) := t j.1 / D
  have hu j : |u j| ≤ R := by
    unfold u; rw [abs_div, abs_of_pos hD]
    exact div_le_div_of_nonneg_right (ht _) hD.le
  have he : Complex.exp (↑(∑ j, -(a * (1 - a) * (u j) ^ 2 / 2) : ℝ)) = limitCF t := by
    unfold limitCF
    congr 2
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun l _ => ?_
    simp only [u, sum_const, card_univ, card_lineagePair, nsmul_eq_mul, div_pow, hD2]
    change M * _ = _
    field_simp
  rw [raw_eq n N w a t hm, ← he]
  refine (joint_error (pairs ℓ n) N w a R u ha0.le hb' hu (hR.trans hr)
    (by unfold R; positivity) (fun z r hr hz hz' => H z r hr hz hz' hc)).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin, card_lineagePair, Nat.cast_mul, errorBound]
  have hpref : (ℓ : ℝ) * M * a * R ^ 2 ≤ 2 * ℓ * K ^ 2 := by
    unfold R
    rw [div_pow, hD2, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have he := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 - a) by linarith)
      (show 0 ≤ (ℓ : ℝ) * M * a * K ^ 2 by positivity)
    linarith
  have hr0 : 0 ≤ R := by unfold R; positivity
  exact mul_le_mul hpref (by linarith [mul_le_mul_of_nonneg_right hR (Real.exp_pos 1).le])
    (by positivity) (by positivity)

private lemma raw_limit {ℓ : ℕ} {n : ℕ → ℕ} {N w : ℕ → ℝ} (h : Regime n N w)
    (t : Fin ℓ → ℝ) :
    Tendsto (fun k => rawCF (n k) (N k) (w k) t) atTop (nhds (limitCF t)) := by
  let K := ∑ i, |t i|
  have hK : 0 ≤ K := by unfold K; positivity
  have ht i : |t i| ≤ K :=
    single_le_sum (f := fun i => |t i|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have hc : Tendsto (fun k => cap (N k * w k)) atTop (nhds 0) :=
    (tendsto_atTop_mono (fun k => le_add_of_nonneg_left (show 0 ≤ (1 : ℝ) by norm_num))
      h.scaled_increases).const_div_atTop 2
  have hr : Tendsto (fun k => radius K (n k) (N k * w k)) atTop (nhds 0) := by
    simpa [radius] using (((h.many_pairs.const_mul 24).sqrt).const_mul K)
  have hs : Tendsto (fun k => ((ℓ * n k : ℕ) : ℝ) * cap (N k * w k)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun k => 2 * (ℓ : ℝ) * ((n k : ℝ) / (N k * w k))) atTop (nhds 0)
        by simpa using h.sparse_sample.const_mul (2 * (ℓ : ℝ))) ?_ ?_
    · exact Eventually.of_forall fun k => by
        have := h.population_pos k; have := h.threshold_pos k; unfold cap; positivity
    · refine Eventually.of_forall fun k => ?_
      have hv := mul_pos (h.population_pos k) (h.threshold_pos k)
      rw [Nat.cast_mul, cap, show 2 * (ℓ : ℝ) * ((n k : ℝ) / (N k * w k)) =
        ℓ * (n k : ℝ) * (2 / (N k * w k)) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hv
        (by linarith)) (by positivity)
  have hb : Tendsto (fun k => pairError (ℓ * n k) (cap (N k * w k))) atTop (nhds 0) := by
    have he (b : ℕ) (p : ℝ) :
        pairError b p = 1024 * (b * p) + 8192 * (b * p) ^ 2 := by unfold pairError; ring
    simp_rw [he]
    simpa using (hs.const_mul 1024).add ((hs.pow 2).const_mul 8192)
  have he : Tendsto (fun k => errorBound ℓ (n k) K (N k * w k)) atTop (nhds 0) := by
    simpa [errorBound] using (((hb.const_mul 4).add (hr.mul_const (Real.exp 1))).add
      (hc.const_mul 5)).const_mul (2 * (ℓ : ℝ) * K ^ 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun k => norm_nonneg _) ?_
  filter_upwards [h.sample_increases.eventually (eventually_ge_atTop 2),
    h.scaled_increases.eventually (eventually_ge_atTop 1),
    hc.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    hr.eventually (gt_mem_nhds zero_lt_one)] with k hn hv hp hr'
  exact raw_bound t _ _ _ K hn (h.population_pos k) (h.threshold_pos k) hv hK ht hp.le hr'.le

private lemma lift_limit {ℓ : ℕ} {n : ℕ → ℕ} {N w : ℕ → ℝ} (h : Regime n N w) :
    TendstoInDistribution
      (fun k ω => WithLp.toLp 2 (blockSum (ℓ := ℓ) (n k) (N k) (w k) ω))
      atTop (WithLp.toLp 2) (fun k => law (ℓ * n k))
      (Measure.pi fun _ : Fin ℓ => gaussianReal 0 1) := by
  have hm k := (WithLp.measurable_toLp 2 _).comp (meas_block ℓ (n k) (N k) (w k))
  refine TendstoInDistribution.of_tendsto_charFun
    (fun k => (hm k).aemeasurable) (WithLp.measurable_toLp 2 _).aemeasurable fun t => ?_
  have E (y : Fin ℓ → ℝ) : inner ℝ (WithLp.toLp 2 y) t = ∑ i, t.ofLp i * y i := by
    simp [PiLp.inner_apply, RCLike.inner_apply]
  have H := raw_limit h t.ofLp
  rw [← gaussian_cf] at H
  have calcCF {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Fin ℓ → ℝ)
      (hX : Measurable X) :
      charFun (μ.map (fun ω => WithLp.toLp 2 (X ω))) t =
      ∫ ω, phase (∑ i, t.ofLp i * X ω i) ∂μ := by
    have hY : Measurable (fun ω => WithLp.toLp 2 (X ω)) :=
      (WithLp.measurable_toLp 2 _).comp hX
    rw [charFun_apply, integral_map hY.aemeasurable (by fun_prop)]
    simp only [E, phase]
  have hm' : charFun ((Measure.pi fun _ : Fin ℓ => gaussianReal 0 1).map
      (WithLp.toLp 2)) t = _ := calcCF (Measure.pi fun _ : Fin ℓ => gaussianReal 0 1)
        id measurable_id
  rw [hm']
  simp_rw [calcCF _ _ (meas_block ℓ _ _ _)]
  exact H

end

/-- Spanning-segment version of Theorem 4.3. Fixed, disjoint, equally sized samples are blocks
of one pooled tree. `N` is the population gene-copy count (`2D` for `D` diploid individuals); `w`
is in Morgans and one coalescent unit equals `N` generations. Only the limit is a product of
independent standard normals. -/
public theorem tendsto_standardized_spanning_blocks (ℓ : ℕ) (n : ℕ → ℕ) (N w : ℕ → ℝ)
    (hscale : Regime n N w)
    (hsign : ∀ᶠ k in atTop, ∀ i : Fin ℓ, ConditionalSign (law (ℓ * n k))
      (fun s : LineagePair (n k) => hit .spanning (N k) (w k) (blockPair i s))) :
    TendstoInDistribution (fun k ω (i : Fin ℓ) => normalizedCenteredSum (law (ℓ * n k))
      (fun s : LineagePair (n k) => hit .spanning (N k) (w k) (blockPair i s)) ω) atTop id
      (fun k => law (ℓ * n k)) (Measure.pi fun _ : Fin ℓ => gaussianReal 0 1)
    := by
  -- The characteristic function estimate already holds under the scaling regime alone.
  have _ := hsign
  exact (lift_limit (ℓ := ℓ) hscale).continuous_comp (PiLp.continuous_ofLp 2 _)

end WantedExt.Biology.PopulationGenetics.Coalescent.DetectableIBD
