/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.CommunityRecoveryGridConverse
public import Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.Interval.Finset.Fin

/-!
# Exact community recovery from ring cliques

The theorem `ringCliques_exists_worstCaseError_tendsto_zero` proves achievability of the
information limit for fixed-size cliques. Likelihood comparisons in overlapping windows control
local disagreement. A global likelihood comparison then bounds the error using cliques with
exactly one changed label.

## References

* Yuxin Chen, Govinda Kamath, Changho Suh and David Tse, "Community Recovery in Graphs with
  Locality", ICML 2016, PMLR 48; preprint arXiv:1602.03828, Section 4.2 and Theorem 5.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted

open Filter Topology MeasureTheory
open Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
open scoped NNReal ENNReal

/- Likelihood bounds for the Poisson experiment. -/

private noncomputable def root (x : ℝ≥0∞) : ℝ≥0∞ := x ^ (1 / 2 : ℝ)

private theorem root_mul (x y : ℝ≥0∞) : root (x * y) = root x * root y :=
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

private theorem root_sq (x : ℝ≥0∞) : root (x * x) = x := by
  rw [root_mul, ← pow_two, root, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem root_ofReal {x : ℝ} (hx : 0 ≤ x) :
    root (ENNReal.ofReal x) = ENNReal.ofReal (√x) := by
  rw [root, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)]

private theorem root_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    root (∏ i ∈ s, f i) = ∏ i ∈ s, root (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [root]
  | insert i s hi ih => simp [hi, ih, root_mul]

private noncomputable def affinity {α : Type*} (q₀ q₁ : PMF α) : ℝ≥0∞ :=
  ∑' x, root (q₀ x * q₁ x)

private theorem affinity_finite {α : Type*} [Fintype α] (q₀ q₁ : PMF α) :
    affinity q₀ q₁ =
      ENNReal.ofReal (∑ x, √((q₀ x).toReal * (q₁ x).toReal)) := by
  rw [affinity, tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.sqrt_nonneg _)]
  exact Finset.sum_congr rfl fun x _ => by
    rw [← ENNReal.toReal_mul, ← root_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top (q₀.apply_ne_top x) (q₁.apply_ne_top x))]

private theorem affinity_poissonSamples {α : Type*} [Finite α]
    (lam : ℝ≥0) (q₀ q₁ : PMF α) :
    affinity (poissonSamples lam q₀) (poissonSamples lam q₁) =
      ENNReal.ofReal (Real.exp (-(lam : ℝ) * (1 - (affinity q₀ q₁).toReal))) := by
  let _ := Fintype.ofFinite α
  let w : α → ℝ≥0∞ := fun x => root (q₀ x * q₁ x)
  let a : ℝ := (affinity q₀ q₁).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hsum : ∑ x, w x = ENNReal.ofReal a := by
    have h : affinity q₀ q₁ ≠ ∞ := by rw [affinity_finite]; exact ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_toReal h, affinity, tsum_fintype]
  have hl (xs : List α) :
      root (poissonSamples lam q₀ xs * poissonSamples lam q₁ xs) =
        ENNReal.ofReal (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ xs.length / xs.length.factorial) *
          (xs.map w).prod := by
    rw [poissonSamples_apply, poissonSamples_apply, mul_mul_mul_comm, root_mul, root_sq]
    congr 1
    rw [← List.prod_map_mul]
    induction xs with
    | nil => simp [root]
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, root_mul (q₀ x * q₁ x), ih]
      rfl
  have ht (k : ℕ) :
      (∑ f : Fin k → α, ((List.ofFn f).map w).prod) = (ENNReal.ofReal a) ^ k := by
    simp_rw [List.map_ofFn, List.prod_ofFn, Function.comp_apply]
    rw [← Fintype.prod_sum]
    simp [hsum]
  rw [affinity]
  simp_rw [hl]
  rw [← (List.equivSigmaTuple (α := α)).symm.tsum_eq, tsum_sigma']
  simp only [List.equivSigmaTuple_symm_apply, List.length_ofFn, tsum_fintype,
    ← Finset.mul_sum, ht, ← ENNReal.ofReal_pow ha]
  have hcoef (k : ℕ) :
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / k.factorial * a ^ k =
        Real.exp (-(lam : ℝ)) * (((lam : ℝ) * a) ^ k / k.factorial) := by
    rw [mul_pow]
    ring
  have hnonneg (k : ℕ) : 0 ≤ Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / k.factorial :=
    by positivity
  simp_rw [← ENNReal.ofReal_mul (hnonneg _), hcoef]
  have hs : HasSum (fun k : ℕ => Real.exp (-(lam : ℝ)) *
      (((lam : ℝ) * a) ^ k / k.factorial)) (Real.exp (-(lam : ℝ) * (1 - a))) := by
    convert (NormedSpace.expSeries_div_hasSum_exp ((lam : ℝ) * a)).mul_left
      (Real.exp (-(lam : ℝ))) using 1
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    congr 1
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable, hs.tsum_eq]

private theorem sqrt_mul_le_average {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_mul ha]
  nlinarith [sq_nonneg (√a - √b), Real.sq_sqrt ha, Real.sq_sqrt hb]

private theorem affinity_le_one {α : Type*} [Finite α] (q₀ q₁ : PMF α) :
    affinity q₀ q₁ ≤ 1 := by
  let _ := Fintype.ofFinite α
  have hsum (q : PMF α) : ∑ x, (q x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun x _ => q.apply_ne_top x)]
    have h : ∑ x, q x = 1 := by simpa only [tsum_fintype] using q.tsum_coe
    rw [h, ENNReal.toReal_one]
  rw [affinity_finite, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  calc
    ∑ x, √((q₀ x).toReal * (q₁ x).toReal) ≤
        ∑ x, ((q₀ x).toReal + (q₁ x).toReal) / 2 :=
      Finset.sum_le_sum fun _ _ => sqrt_mul_le_average ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, hsum, hsum]; norm_num

private theorem affinity_lt_one {α : Type*} [Finite α] (q₀ q₁ : PMF α)
    (hne : q₀ ≠ q₁) : affinity q₀ q₁ < 1 := by
  classical
  let _ := Fintype.ofFinite α
  have hsum (q : PMF α) : ∑ x, (q x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun x _ => q.apply_ne_top x)]
    have h : ∑ x, q x = 1 := by simpa only [tsum_fintype] using q.tsum_coe
    rw [h, ENNReal.toReal_one]
  have hw : ∃ x, (q₀ x).toReal ≠ (q₁ x).toReal := by
    by_contra! h
    exact hne (PMF.ext fun x => (ENNReal.toReal_eq_toReal_iff' (q₀.apply_ne_top x)
      (q₁.apply_ne_top x)).mp (h x))
  obtain ⟨x, hx⟩ := hw
  have hx' : √(q₀ x).toReal ≠ √(q₁ x).toReal := fun he =>
    hx ((Real.sqrt_inj ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp he)
  have hlt : √((q₀ x).toReal * (q₁ x).toReal) < ((q₀ x).toReal + (q₁ x).toReal) / 2 := by
    rw [Real.sqrt_mul ENNReal.toReal_nonneg]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx'),
      Real.sq_sqrt (ENNReal.toReal_nonneg (a := q₀ x)),
      Real.sq_sqrt (ENNReal.toReal_nonneg (a := q₁ x))]
  rw [affinity_finite, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  calc
    ∑ y, √((q₀ y).toReal * (q₁ y).toReal) <
        ∑ y, ((q₀ y).toReal + (q₁ y).toReal) / 2 :=
      Finset.sum_lt_sum
        (fun _ _ => sqrt_mul_le_average ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        ⟨x, Finset.mem_univ _, hlt⟩
    _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, hsum, hsum]; norm_num

private theorem measure_le_tsum_root {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] (μ ν : Measure Ω) {A : Set Ω}
    (h : ∀ ω ∈ A, μ {ω} ≤ ν {ω}) :
    μ A ≤ ∑' ω, root (μ {ω} * ν {ω}) := by
  rw [← Measure.tsum_indicator_apply_singleton _ _ (Set.to_countable _).measurableSet]
  refine tsum_le_tsum fun ω => ?_
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω]
    calc
      μ {ω} = root (μ {ω} * μ {ω}) := (root_sq _).symm
      _ ≤ root (μ {ω} * ν {ω}) :=
        ENNReal.rpow_le_rpow (mul_le_mul_right (h ω hω) _) (by norm_num)
  · simp [hω]

private theorem tsum_prod_of_tsum_ne_top {ι Ω : Type*} [Fintype ι] [Countable Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (f : ι → Ω → ℝ≥0∞)
    (hf : ∀ i, (∑' x, f i x) ≠ ∞) :
    (∑' z : ι → Ω, ∏ i, f i (z i)) = ∏ i, ∑' x, f i x := by
  let μ (i : ι) := (Measure.count : Measure Ω).withDensity (f i)
  have hμ (i : ι) : μ i Set.univ = ∑' x, f i x := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
  have (i : ι) : IsFiniteMeasure (μ i) := ⟨(hμ i).trans_lt (lt_top_iff_ne_top.mpr (hf i))⟩
  have hs (i : ι) (x : Ω) : μ i {x} = f i x := by
    rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
      Measure.count_singleton, mul_one]
  calc
    (∑' z : ι → Ω, ∏ i, f i (z i)) = ∑' z : ι → Ω, (Measure.pi μ) {z} := by
      simp only [Measure.pi_singleton, hs]
    _ = Measure.pi μ Set.univ := by
      simpa using (Measure.tsum_indicator_apply_singleton (Measure.pi μ) Set.univ
        MeasurableSet.univ)
    _ = ∏ i, ∑' x, f i x := by rw [Measure.pi_univ]; simp only [hμ]

private theorem pmf_map_sampleList_singleton {α : Type*} (q : PMF (List α)) (z : SampleList α) :
    (q.map SampleList.mk).toMeasure {z} = q z.toList := by
  have hpre : SampleList.mk ⁻¹' {z} = {z.toList} := by
    cases z
    ext l
    simp
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (measurableSet_singleton _),
    PMF.toOuterMeasure_map_apply, hpre, PMF.toOuterMeasure_apply_singleton]

private theorem lwiseLaw_at {V : Type*} {L : ℕ} (H : Finset (Fin L → V)) (lam : ℝ≥0)
    (p : unitInterval) (X : V → Bool) (z : H → SampleList (Fin L → Bool)) :
    lwiseLaw H lam p X {z} =
      ∏ e : H, poissonSamples lam (lwiseSample p (X ∘ e.1)) (z e).toList := by
  rw [lwiseLaw, Measure.pi_singleton]
  simp only [pmf_map_sampleList_singleton]

private noncomputable def loss {L : ℕ} (p : unitInterval) (x y : Fin L → Bool) : ℝ :=
  1 - (affinity (lwiseSample p x) (lwiseSample p y)).toReal

private theorem loss_nonneg {L : ℕ} (p : unitInterval) (x y : Fin L → Bool) :
    0 ≤ loss p x y :=
  sub_nonneg.mpr (by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (affinity_le_one _ _))

private theorem compare_lwiseLaw {V : Type*} {L : ℕ} (H : Finset (Fin L → V)) (lam : ℝ≥0)
    (p : unitInterval) (X Y : V → Bool) :
    lwiseLaw H lam p X {z | lwiseLaw H lam p X {z} ≤ lwiseLaw H lam p Y {z}} ≤
      ENNReal.ofReal (Real.exp (-(lam : ℝ) * ∑ e : H, loss p (X ∘ e.1) (Y ∘ e.1))) := by
  let q₀ (e : H) := lwiseSample p (X ∘ e.1)
  let q₁ (e : H) := lwiseSample p (Y ∘ e.1)
  let f (e : H) (z : SampleList (Fin L → Bool)) :=
    root (poissonSamples lam (q₀ e) z.toList * poissonSamples lam (q₁ e) z.toList)
  let eList : SampleList (Fin L → Bool) ≃ List (Fin L → Bool) :=
    ⟨SampleList.toList, SampleList.mk, fun x => by cases x; rfl, fun _ => rfl⟩
  have : Countable (SampleList (Fin L → Bool)) := eList.injective.countable
  have hm (e : H) : ∑' z, f e z =
      ENNReal.ofReal (Real.exp (-(lam : ℝ) * loss p (X ∘ e.1) (Y ∘ e.1))) := by
    rw [← eList.symm.tsum_eq]
    exact affinity_poissonSamples lam (q₀ e) (q₁ e)
  apply (measure_le_tsum_root _ _ (fun _ h => h)).trans
  simp_rw [lwiseLaw_at, ← Finset.prod_mul_distrib, root_prod]
  change (∑' z : H → SampleList (Fin L → Bool), ∏ e, f e (z e)) ≤ _
  rw [tsum_prod_of_tsum_ne_top f (fun i => by rw [hm]; exact ENNReal.ofReal_ne_top)]
  simp_rw [hm]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
    Finset.mul_sum]

/- The contribution of a clique on which exactly one label changes. -/

private def disagreements {V : Type*} [Fintype V] (X Y : V → Bool) : Finset V :=
  Finset.univ.filter fun i => X i ≠ Y i

private noncomputable def wordMass (L : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (p ^ k * (1 - p) ^ (L - k) + (1 - p) ^ k * p ^ (L - k)) / 2

private theorem wordMass_nonneg (L : ℕ) (p : unitInterval) (k : ℕ) :
    0 ≤ wordMass L p k := by
  have := unitInterval.nonneg p
  have := sub_nonneg.mpr (unitInterval.le_one p)
  unfold wordMass
  positivity

private theorem wordMass_lwiseSample {L : ℕ} (p : unitInterval) (X z : Fin L → Bool) :
    (lwiseSample p X z).toReal = wordMass L p (disagreements X z).card := by
  have h₀ (i : Fin L) :
      flipMass p (xor (z i) (X i)) =
        if X i ≠ z i then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by
    cases X i <;> cases z i <;> simp [flipMass]
  have h₁ (i : Fin L) :
      flipMass p (!xor (z i) (X i)) =
        if X i ≠ z i then ENNReal.ofReal (1 - p) else ENNReal.ofReal p := by
    cases X i <;> cases z i <;> simp [flipMass]
  have hc : (Finset.univ.filter (fun i => ¬X i ≠ z i)).card =
      L - (disagreements X z).card := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => X i ≠ z i)
    rw [Finset.card_univ, Fintype.card_fin] at h
    unfold disagreements
    omega
  rw [lwiseSample, PMF.ofFintype_apply]
  simp_rw [h₀, h₁, Finset.prod_ite, Finset.prod_const, hc, disagreements]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (unitInterval.nonneg p),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (unitInterval.le_one p)), wordMass]
  ring

private theorem sample_flip_observation {L : ℕ} (p : unitInterval) (X z : Fin L → Bool) :
    lwiseSample p X (flipLabels z) = lwiseSample p X z := by
  simp only [lwiseSample, PMF.ofFintype_apply, flipLabels, Bool.not_xor, Bool.not_not]
  rw [add_comm]

private theorem disagreements_single_flip {L : ℕ} {X Y z : Fin L → Bool} {i : Fin L}
    (h : ∀ j, X j ≠ Y j ↔ j = i) (hz : z i = X i) :
    disagreements Y z = insert i (disagreements X z) := by
  ext j
  by_cases hj : j = i
  · subst j
    simpa [disagreements, hz, ne_comm] using (h i).mpr rfl
  · have he : X j = Y j := not_not.mp fun hn => hj ((h j).mp hn)
    simp [disagreements, hj, he]

private theorem sum_disagreement_card {L : ℕ} (X : Fin L → Bool) (i : Fin L) (f : ℕ → ℝ) :
    (∑ z ∈ (Finset.univ.filter fun z : Fin L → Bool => z i = X i),
      f (disagreements X z).card) =
        ∑ k : Fin L, ((L - 1).choose k : ℝ) * f k := by
  classical
  let U : Finset (Fin L) := Finset.univ.erase i
  have hU : U.card = L - 1 := by simp [U]
  have hsum :
      (∑ z ∈ (Finset.univ.filter fun z : Fin L → Bool => z i = X i),
        f (disagreements X z).card) =
      ∑ S ∈ U.powerset, f S.card := by
    apply Finset.sum_bij (fun z _ => disagreements X z)
    · intro z hz
      refine Finset.mem_powerset.mpr fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, disagreements] at hz hj
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      exact hj hz.symm
    · intro a _ b _ hab
      funext j
      have he : X j ≠ a j ↔ X j ≠ b j := by
        simpa only [disagreements, Finset.mem_filter, Finset.mem_univ, true_and] using
          Finset.ext_iff.mp hab j
      cases hx : X j <;> cases ha : a j <;> cases hb : b j <;> simp_all
    · intro S hS
      have hi : i ∉ S := fun hi => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS hi)).1 rfl
      refine ⟨fun j => if j ∈ S then !X j else X j, by simp [hi], ?_⟩
      ext j
      by_cases hj : j ∈ S
      · cases X j <;> simp [disagreements, hj]
      · simp [disagreements, hj]
    · intro z hz
      rfl
  rw [hsum]
  have hL : L - 1 + 1 = L := by have := i.isLt; omega
  rw [Finset.sum_powerset_apply_card, hU, hL]
  simp only [nsmul_eq_mul]
  exact (Fin.sum_univ_eq_sum_range (fun k => ((L - 1).choose k : ℝ) * f k) L).symm

private theorem one_flip_coefficient {L : ℕ} {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {X Y : Fin L → Bool} {i : Fin L} (hi : ∀ j, X j ≠ Y j ↔ j = i) :
    (affinity (lwiseSample p X) (lwiseSample p Y)).toReal =
      Real.exp (-MathlibExt.InformationTheory.chernoffInformation (lwiseP0 L p) (lwiseP1 L p)) := by
  classical
  let good := Finset.univ.filter (fun z : Fin L → Bool => z i = X i)
  let g (z : Fin L → Bool) : ℝ :=
    √((lwiseSample p X z).toReal * (lwiseSample p Y z).toReal)
  let f (k : ℕ) : ℝ := √(wordMass L p k * wordMass L p (k + 1))
  have hgood : (∑ z ∈ good, g z) = ∑ k : Fin L, ((L - 1).choose k : ℝ) * f k := by
    rw [← sum_disagreement_card X i f]
    refine Finset.sum_congr rfl fun z hz => ?_
    have he : z i = X i := (Finset.mem_filter.mp hz).2
    have hn : i ∉ disagreements X z := by simp [disagreements, he]
    simp only [g, f, wordMass_lwiseSample, disagreements_single_flip hi he,
      Finset.card_insert_of_notMem hn]
  have hsplit : ∑ z, g z = 2 * ∑ z ∈ good, g z := by
    have heq : ∑ z ∈ Finset.univ.filter (fun z : Fin L → Bool => ¬z i = X i), g z =
        ∑ z ∈ good, g z := by
      refine Finset.sum_nbij' flipLabels flipLabels ?_ ?_ ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, good, flipLabels] at hz ⊢
        cases hx : X i <;> cases hzi : z i <;> simp_all
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, good, flipLabels] at hz ⊢
        cases hx : X i <;> cases hzi : z i <;> simp_all
      · exact fun z _ => flipLabels_flipLabels z
      · exact fun z _ => flipLabels_flipLabels z
      · intro z _
        simp only [g, sample_flip_observation]
    rw [← Finset.sum_filter_add_sum_filter_not (p := fun z : Fin L → Bool => z i = X i)
      (s := Finset.univ), heq, ← two_mul]
  rw [affinity_finite, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)]
  change ∑ z, g z = _
  have hL : 1 ≤ L := Nat.zero_lt_of_lt i.isLt
  rw [hsplit, hgood, Finset.mul_sum, chernoffInformation_lwiseP0_lwiseP1 hL hp₀ hp₁,
    neg_neg, Real.exp_log]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have h (k : ℕ) : 2 * wordMass L p k =
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (L - k) +
        (1 - (p : ℝ)) ^ k * (p : ℝ) ^ (L - k) := by
      unfold wordMass
      ring
    rw [Nat.sub_sub, ← h, ← h, mul_mul_mul_comm, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2 * 2)]
    rw [Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [f]
    ring
  · have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp₁
    exact Finset.sum_pos (fun k _ => mul_pos
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Real.sqrt_pos.mpr (by positivity)))
      ⟨i, Finset.mem_univ i⟩

private noncomputable def oneFlipLoss (L : ℕ) (p : unitInterval) : ℝ :=
  1 - Real.exp (-MathlibExt.InformationTheory.chernoffInformation (lwiseP0 L p) (lwiseP1 L p))

private theorem oneFlipLoss_pos {L : ℕ} (hL : 2 ≤ L) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) : 0 < oneFlipLoss L p := by
  let i : Fin L := ⟨0, by omega⟩
  let X : Fin L → Bool := fun _ => false
  let Y : Fin L → Bool := fun j => decide (j = i)
  have hXY (j : Fin L) : X j ≠ Y j ↔ j = i := by simp [X, Y]
  have hne : lwiseSample p X ≠ lwiseSample p Y := by
    intro he
    have hm := congrArg (fun q : PMF (Fin L → Bool) => (q X).toReal) he
    have h0 : disagreements X X = ∅ := by simp [disagreements]
    rw [wordMass_lwiseSample, wordMass_lwiseSample,
      disagreements_single_flip hXY rfl, h0] at hm
    have hpas : (p : ℝ) < 1 - p := by linarith
    have hpow : (p : ℝ) ^ (L - 1) < (1 - (p : ℝ)) ^ (L - 1) :=
      pow_lt_pow_left₀ hpas hp₀.le (by omega)
    have hprod := mul_pos (sub_pos.mpr hpas) (sub_pos.mpr hpow)
    have hm' : wordMass L p 0 = wordMass L p 1 := by simpa using hm
    have pe (a : ℝ) : a ^ L = a ^ (L - 1) * a :=
      (congrArg (fun k : ℕ => a ^ k) (Nat.sub_add_cancel (by omega : 1 ≤ L)).symm).trans
        (pow_succ _ _)
    simp only [wordMass, pow_zero, one_mul, Nat.sub_zero, pow_one, pe] at hm'
    clear hm
    nlinarith
  have hlt := ENNReal.toReal_strict_mono ENNReal.one_ne_top (affinity_lt_one _ _ hne)
  rw [one_flip_coefficient hp₀ (by linarith) hXY, ENNReal.toReal_one] at hlt
  exact sub_pos.mpr hlt

/- Clique incidence and the cardinalities of cyclic windows. -/

private def vertices {V : Type*} [DecidableEq V] {L : ℕ} (e : Fin L → V) : Finset V :=
  Finset.univ.image e

private theorem mem_vertices {V : Type*} [DecidableEq V] {L : ℕ} {e : Fin L → V} {v : V} :
    v ∈ vertices e ↔ ∃ i, e i = v := by
  simp [vertices]

private theorem ringClique_mono {n r L : ℕ} {e : Fin L → Fin n}
    (he : e ∈ ringCliques n r L) : StrictMono e :=
  (Finset.mem_filter.mp he).2.1

private theorem vertices_card {n r L : ℕ} {e : Fin L → Fin n} (he : e ∈ ringCliques n r L) :
    (vertices e).card = L := by
  simp [vertices, Finset.card_image_of_injective _ (ringClique_mono he).injective]

private theorem vertices_inj {n r L : ℕ} {e f : Fin L → Fin n}
    (he : e ∈ ringCliques n r L) (hf : f ∈ ringCliques n r L)
    (h : vertices e = vertices f) : e = f := by
  have heq : e = (vertices e).orderEmbOfFin (vertices_card he) :=
    Finset.orderEmbOfFin_unique _ (fun i => mem_vertices.mpr ⟨i, rfl⟩) (ringClique_mono he)
  have hfq : f = (vertices e).orderEmbOfFin (vertices_card he) :=
    Finset.orderEmbOfFin_unique _ (fun i => h ▸ mem_vertices.mpr ⟨i, rfl⟩) (ringClique_mono hf)
  exact heq.trans hfq.symm

private def cliqueSets (n r L : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard L).filter fun S =>
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (ringGraph n r).Adj i j

private theorem mem_cliqueSets {n r L : ℕ} {S : Finset (Fin n)} :
    S ∈ cliqueSets n r L ↔ S.card = L ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (ringGraph n r).Adj i j := by
  simp [cliqueSets, Finset.mem_powersetCard]

private theorem vertices_mem_cliqueSets {n r L : ℕ} {e : Fin L → Fin n}
    (he : e ∈ ringCliques n r L) : vertices e ∈ cliqueSets n r L := by
  refine mem_cliqueSets.mpr ⟨vertices_card he, ?_⟩
  intro i hi j hj hne
  obtain ⟨a, rfl⟩ := mem_vertices.mp hi
  obtain ⟨b, rfl⟩ := mem_vertices.mp hj
  exact (Finset.mem_filter.mp he).2.2 a b (ne_of_apply_ne e hne)

private theorem cliqueSets_rep {n r L : ℕ} {S : Finset (Fin n)} (hS : S ∈ cliqueSets n r L) :
    ∃ e ∈ ringCliques n r L, vertices e = S := by
  obtain ⟨hcard, hclique⟩ := mem_cliqueSets.mp hS
  refine ⟨S.orderEmbOfFin hcard, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
    S.image_orderEmbOfFin_univ hcard⟩
  · exact (S.orderEmbOfFin hcard).strictMono
  · intro a b hab
    exact hclique _ (S.orderEmbOfFin_mem _ _) _ (S.orderEmbOfFin_mem _ _)
      ((S.orderEmbOfFin hcard).injective.ne hab)

private theorem cards_cliqueSets {n r L : ℕ} (P : Finset (Fin n) → Prop) [DecidablePred P] :
    ((ringCliques n r L).filter (fun e => P (vertices e))).card =
      ((cliqueSets n r L).filter P).card := by
  apply Finset.card_nbij vertices
  · intro e he
    exact Finset.mem_filter.mpr ⟨vertices_mem_cliqueSets (Finset.mem_filter.mp he).1,
      (Finset.mem_filter.mp he).2⟩
  · intro e he f hf h
    exact vertices_inj (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 h
  · intro S hS
    obtain ⟨e, he, hr⟩ := cliqueSets_rep (Finset.mem_filter.mp hS).1
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hr ▸ (Finset.mem_filter.mp hS).2⟩, hr⟩

private def arc {n : ℕ} (i : Fin n) (s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => ((j - i : Fin n) : ℕ) ≤ s

private theorem mem_arc {n s : ℕ} {i j : Fin n} :
    j ∈ arc i s ↔ ((j - i : Fin n) : ℕ) ≤ s := by
  simp [arc]

private theorem arc_card {n s : ℕ} (i : Fin n) (hs : s < n) :
    (arc i s).card = s + 1 := by
  have : NeZero n := ⟨by omega⟩
  let a : Fin n := ⟨s, hs⟩
  have he : arc i s = (Finset.Iic a).map (Equiv.addRight i).toEmbedding := by
    ext j
    simp only [mem_arc, Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_Iic]
    change _ ↔ ∃ k ≤ a, k + i = j
    refine ⟨fun h => ⟨j - i, h, sub_add_cancel _ _⟩, ?_⟩
    rintro ⟨k, hk, rfl⟩
    rw [add_sub_cancel_right]
    exact hk
  rw [he, Finset.card_map, Fin.card_Iic]

private theorem arc_adj {n r s : ℕ} (hs : s ≤ r) {i j k : Fin n}
    (hj : j ∈ arc i s) (hk : k ∈ arc i s) (hne : j ≠ k) : (ringGraph n r).Adj j k := by
  have : NeZero n := ⟨by have := i.isLt; omega⟩
  have hj' := mem_arc.mp hj
  have hk' := mem_arc.mp hk
  have he : (j - i) - (k - i) = j - k := by abel
  have he' : (k - i) - (j - i) = k - j := by abel
  refine ⟨hne, ?_⟩
  rcases le_total (j - i) (k - i) with h | h
  · right
    rw [← he', Fin.sub_val_of_le h]
    exact (Nat.sub_le ..).trans (hk'.trans hs)
  · left
    rw [← he, Fin.sub_val_of_le h]
    exact (Nat.sub_le ..).trans (hj'.trans hs)

private theorem adj_mem_arcs {n r : ℕ} {i j : Fin n} (h : (ringGraph n r).Adj i j) :
    j ∈ arc i (min r (n - 1)) ∪ arc (i - (⟨min r (n - 1),
      by have := i.isLt; omega⟩ : Fin n)) (min r (n - 1)) := by
  have : NeZero n := ⟨by have := i.isLt; omega⟩
  let s := min r (n - 1)
  let k : Fin n := ⟨s, by dsimp [s]; have := i.isLt; omega⟩
  change j ∈ arc i s ∪ arc (i - k) s
  rw [Finset.mem_union, mem_arc, mem_arc]
  have hmax (a : Fin n) : (a : ℕ) ≤ n - 1 := by have := a.isLt; omega
  rcases h.2 with hji | hij
  · right
    have hk : i - j ≤ k := Nat.le_min.mpr ⟨hji, hmax _⟩
    rw [show j - (i - k) = k - (i - j) by abel, Fin.sub_val_of_le hk]
    exact Nat.sub_le ..
  · exact Or.inl (Nat.le_min.mpr ⟨hij, hmax _⟩)

private theorem arc_overlap {n s : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (arc i s).erase i ⊆ arc (i + (⟨1, hn⟩ : Fin n)) s := by
  have : NeZero n := ⟨by omega⟩
  intro j hj
  obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
  have hnz : ((j - i : Fin n) : ℕ) ≠ 0 := by
    intro h
    exact hne (sub_eq_zero.mp (Fin.ext h : j - i = 0))
  rw [mem_arc] at hj ⊢
  let k : Fin n := ⟨1, hn⟩
  have hk : k ≤ j - i := by change 1 ≤ ((j - i : Fin n) : ℕ); omega
  rw [show j - (i + k) = (j - i) - k by abel, Fin.sub_val_of_le hk]
  exact (Nat.sub_le ..).trans hj

private def incident {n : ℕ} (r L : ℕ) (v : Fin n) : Finset (Finset (Fin n)) :=
  (cliqueSets n r L).filter (v ∈ ·)

private theorem incident_card_eq {n r L : ℕ} (v w : Fin n) :
    (incident r L v).card = (incident r L w).card := by
  have : NeZero n := ⟨by have := v.isLt; omega⟩
  let t : Fin n := w - v
  let rot : Fin n ≃ Fin n := Equiv.addRight t
  have hr (i j : Fin n) : (ringGraph n r).Adj (rot i) (rot j) ↔ (ringGraph n r).Adj i j := by
    change (i + t ≠ j + t ∧
      (((i + t - (j + t) : Fin n) : ℕ) ≤ r ∨ ((j + t - (i + t) : Fin n) : ℕ) ≤ r)) ↔
      i ≠ j ∧ (((i - j : Fin n) : ℕ) ≤ r ∨ ((j - i : Fin n) : ℕ) ≤ r)
    simp only [add_sub_add_right_eq_sub]
    exact and_congr_left fun _ => not_congr (add_left_inj t)
  have hw : rot v = w := by
    change v + (w - v) = w
    abel
  have map_mem (e : Fin n ≃ Fin n)
      (ha : ∀ i j, (ringGraph n r).Adj (e i) (e j) ↔ (ringGraph n r).Adj i j)
      {a b : Fin n} (hab : e a = b) {S} (hS : S ∈ incident r L a) :
      S.map e.toEmbedding ∈ incident r L b := by
    obtain ⟨hC, hV⟩ := Finset.mem_filter.mp hS
    obtain ⟨hcard, haS⟩ := mem_cliqueSets.mp hC
    refine Finset.mem_filter.mpr ⟨mem_cliqueSets.mpr ⟨by simpa using hcard, ?_⟩, ?_⟩
    · intro i hi j hj hne
      obtain ⟨i', hi', hie⟩ := Finset.mem_map.mp hi
      obtain ⟨j', hj', hje⟩ := Finset.mem_map.mp hj
      change e i' = i at hie
      change e j' = j at hje
      rw [← hie, ← hje] at hne ⊢
      exact (ha i' j').mpr (haS i' hi' j' hj' (ne_of_apply_ne e hne))
    · exact Finset.mem_map.mpr ⟨a, hV, hab⟩
  refine Finset.card_nbij' (Finset.map rot.toEmbedding) (Finset.map rot.symm.toEmbedding)
    (fun _ h => map_mem rot hr hw h) (fun _ h => map_mem rot.symm ?_ ?_ h)
    (fun S _ => by ext j; simp) (fun S _ => by ext j; simp)
  · intro i j
    simpa using (hr (rot.symm i) (rot.symm j)).symm
  · exact rot.symm_apply_eq.mpr hw.symm

private theorem degree_sum {n r L : ℕ} (v : Fin n) :
    n * (incident r L v).card = L * (ringCliques n r L).card := by
  classical
  have h := cards_cliqueSets (n := n) (r := r) (L := L) (fun _ => True)
  simp only [Finset.filter_true] at h
  rw [h]
  calc
    n * (incident r L v).card = ∑ i : Fin n, (incident r L i).card := by
      simp_rw [incident_card_eq _ v]
      simp
    _ = ∑ S ∈ cliqueSets n r L, ∑ i : Fin n, if i ∈ S then 1 else 0 := by
      simp only [incident, Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ = L * (cliqueSets n r L).card := by
      simp_rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      rw [Finset.sum_congr rfl (g := fun _ => L)
        (fun S hS => (mem_cliqueSets.mp hS).1)]
      simp [mul_comm]

private theorem card_oneIntersection_ge {n r L : ℕ} (hL : 1 ≤ L)
    (B D : Finset (Fin n)) (hB : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → (ringGraph n r).Adj i j) :
    (B ∩ D).card * ((B \ D).card.choose (L - 1)) ≤
      ((cliqueSets n r L).filter fun S => S ⊆ B ∧ (S ∩ D).card = 1).card := by
  classical
  rw [← Finset.card_powersetCard (s := B \ D) (n := L - 1), ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun a : Fin n × Finset (Fin n) => insert a.1 a.2)
  · rintro ⟨i, S⟩ h
    obtain ⟨hi, hS⟩ := Finset.mem_product.mp h
    obtain ⟨hiB, hiD⟩ := Finset.mem_inter.mp hi
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
    have hab : i ∉ S := fun he => (Finset.mem_sdiff.mp (hsub he)).2 hiD
    have hIB : insert i S ⊆ B := Finset.insert_subset_iff.mpr
      ⟨hiB, fun j hj => (Finset.mem_sdiff.mp (hsub hj)).1⟩
    have hID : insert i S ∩ D = {i} := by
      ext j
      by_cases he : j = i
      · subst j; simp [hiD]
      · exact by
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, he, false_or]
          exact ⟨fun ⟨hj, hjD⟩ => (Finset.mem_sdiff.mp (hsub hj)).2 hjD, False.elim⟩
    refine Finset.mem_filter.mpr ⟨mem_cliqueSets.mpr ⟨?_, ?_⟩, hIB, by simp [hID]⟩
    · rw [Finset.card_insert_of_notMem hab, hcard, Nat.sub_add_cancel hL]
    · exact fun i hi j hj => hB i (hIB hi) j (hIB hj)
  · rintro ⟨i, S⟩ hi ⟨j, T⟩ hj he
    have hiD := (Finset.mem_inter.mp (Finset.mem_product.mp hi).1).2
    have hjD := (Finset.mem_inter.mp (Finset.mem_product.mp hj).1).2
    have hS {a} (ha : a ∈ S) : a ∉ D :=
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hi).2).1 ha)).2
    have hT {a} (ha : a ∈ T) : a ∉ D :=
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hj).2).1 ha)).2
    change insert i S = insert j T at he
    have hij : i = j := by
      have hm : i ∈ insert j T := he ▸ Finset.mem_insert_self i S
      exact (Finset.mem_insert.mp hm).resolve_right (fun h => hT h hiD)
    subst j
    have hs : i ∉ S := fun h => hS h hiD
    have ht : i ∉ T := fun h => hT h hiD
    exact Prod.ext rfl (by simpa [Finset.erase_insert hs, Finset.erase_insert ht] using
      (congrArg (Finset.erase · i) he))

private theorem incident_card_lower {n r L : ℕ} (hL : 1 ≤ L) (v : Fin n) :
    (min r (n - 1)).choose (L - 1) ≤ (incident r L v).card := by
  have : NeZero n := ⟨by have := v.isLt; omega⟩
  let s := min r (n - 1)
  let B := arc v s
  have hv : v ∈ B := by simp [B, mem_arc]
  have hc : B.card = s + 1 := arc_card _ (by dsimp [s]; have := v.isLt; omega)
  have hI : B ∩ {v} = {v} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hv)
  have hD : (B \ {v}).card = s := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv, hc]
    omega
  have hb := card_oneIntersection_ge hL B {v} (fun i hi j hj =>
    arc_adj (min_le_left r (n - 1)) hi hj)
  rw [hI, hD, Finset.card_singleton, one_mul] at hb
  apply hb.trans (Finset.card_le_card ?_)
  intro S hS
  obtain ⟨hCS, _, hD⟩ := Finset.mem_filter.mp hS
  refine Finset.mem_filter.mpr ⟨hCS, ?_⟩
  have hm := Finset.card_pos.mp (by omega : 0 < (S ∩ {v}).card)
  obtain ⟨w, hw⟩ := hm
  have he : w = v := Finset.mem_singleton.mp (Finset.mem_inter.mp hw).2
  exact he ▸ (Finset.mem_inter.mp hw).1

private theorem contain_card_le {n r L : ℕ} {v : Fin n} {J : Finset (Fin n)}
    (hv : v ∈ J) :
    ((cliqueSets n r L).filter fun S => J ⊆ S).card ≤
      (2 * (min r (n - 1) + 1)).choose (L - J.card) := by
  let s := min r (n - 1)
  let B := arc v s ∪ arc (v - (⟨s, by dsimp [s]; have := v.isLt; omega⟩ : Fin n)) s
  have hB : B.card ≤ 2 * (s + 1) := by
    apply (Finset.card_union_le _ _).trans
    simp only [arc_card _ (by dsimp [s]; have := v.isLt; omega : s < n)]
    omega
  apply le_trans ?_ (Nat.choose_le_choose _ hB)
  rw [← Finset.card_powersetCard (s := B) (n := L - J.card)]
  apply Finset.card_le_card_of_injOn (fun S => S \ J)
  · intro S hS
    obtain ⟨hCS, hJS⟩ := Finset.mem_filter.mp hS
    obtain ⟨hc, ha⟩ := mem_cliqueSets.mp hCS
    refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_sdiff_of_subset hJS, hc]⟩
    intro j hj
    obtain ⟨hjS, hjJ⟩ := Finset.mem_sdiff.mp hj
    exact adj_mem_arcs (ha v (hJS hv) j hjS (fun h => hjJ (h ▸ hv)))
  · intro S hS T hT he
    have hJS := (Finset.mem_filter.mp hS).2
    have hJT := (Finset.mem_filter.mp hT).2
    change S \ J = T \ J at he
    calc
      S = S \ J ∪ J := (Finset.sdiff_union_of_subset hJS).symm
      _ = T \ J ∪ J := by rw [he]
      _ = T := Finset.sdiff_union_of_subset hJT

private theorem incident_card_upper {n r L : ℕ} (v : Fin n) :
    (incident r L v).card ≤ (2 * (min r (n - 1) + 1)) ^ (L - 1) := by
  have h := contain_card_le (r := r) (L := L) (Finset.mem_singleton_self v)
  simp only [Finset.singleton_subset_iff, Finset.card_singleton] at h
  exact h.trans (Nat.choose_le_pow _ _)

private theorem singleton_intersection_loss {n r L : ℕ} {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (X Y : Fin n → Bool)
    (e : ringCliques n r L) (h : (vertices e.1 ∩ disagreements X Y).card = 1) :
    loss p (X ∘ e.1) (Y ∘ e.1) = oneFlipLoss L p := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h
  have hv' : v ∈ vertices e.1 := (Finset.mem_inter.mp
    (hv ▸ Finset.mem_singleton_self v : v ∈ vertices e.1 ∩ disagreements X Y)).1
  obtain ⟨i, hi⟩ := mem_vertices.mp hv'
  have he (j : Fin L) : (X ∘ e.1) j ≠ (Y ∘ e.1) j ↔ j = i := by
    have hj : e.1 j ∈ vertices e.1 := mem_vertices.mpr ⟨j, rfl⟩
    have hji : j = i ↔ e.1 j = v := by
      rw [← hi, (ringClique_mono e.2).injective.eq_iff]
    rw [hji, ← Finset.mem_singleton, ← hv]
    simp [hj, disagreements]
  unfold loss oneFlipLoss
  rw [one_flip_coefficient hp₀ hp₁ he]

private def windowDisagreements {n : ℕ} (B : Finset (Fin n)) (X Y : Fin n → Bool) : ℕ :=
  (B ∩ disagreements X Y).card

private theorem window_flip {n : ℕ} (B : Finset (Fin n)) (X Y : Fin n → Bool) :
    B ∩ disagreements X (flipLabels Y) = B \ disagreements X Y := by
  ext i
  cases hx : X i <;> cases hy : Y i <;> simp [disagreements, flipLabels, hx, hy]

private theorem window_symm {n : ℕ} (B : Finset (Fin n)) (X Y : Fin n → Bool) :
    windowDisagreements B X Y = windowDisagreements B Y X := by
  simp only [windowDisagreements, disagreements, ne_comm]

private theorem window_flip_symm {n : ℕ} (B : Finset (Fin n)) (X Y : Fin n → Bool) :
    windowDisagreements B X (flipLabels Y) = windowDisagreements B Y (flipLabels X) := by
  unfold windowDisagreements
  rw [window_flip, window_flip]
  have he : disagreements X Y = disagreements Y X := by
    simp only [disagreements, ne_comm]
  rw [he]

private theorem consistent_orientation {n s k : ℕ} (hn : 2 ≤ n) (hs : s < n)
    (hk : 2 * k < s) (X Y : Fin n → Bool)
    (h : ∀ i : Fin n, windowDisagreements (arc i s) X Y ≤ k ∨
      windowDisagreements (arc i s) X (flipLabels Y) ≤ k) :
    (∀ i : Fin n, windowDisagreements (arc i s) X Y ≤ k) ∨
    (∀ i : Fin n, windowDisagreements (arc i s) X (flipLabels Y) ≤ k) := by
  have : NeZero n := ⟨by omega⟩
  let D := disagreements X Y
  let a : Fin n := ⟨1, hn⟩
  have hcard (i : Fin n) : ((arc i s).erase i).card = s := by
    have hi : i ∈ arc i s := by simp [mem_arc]
    rw [Finset.card_erase_of_mem hi, arc_card i hs, Nat.add_sub_cancel]
  have no_switch (i : Fin n) :
      ¬ (windowDisagreements (arc i s) X Y ≤ k ∧
          windowDisagreements (arc (i + a) s) X (flipLabels Y) ≤ k) ∧
      ¬ (windowDisagreements (arc i s) X (flipLabels Y) ≤ k ∧
          windowDisagreements (arc (i + a) s) X Y ≤ k) := by
    let B := (arc i s).erase i
    have hi : B ⊆ arc i s := Finset.erase_subset _ _
    have hj : B ⊆ arc (i + a) s := arc_overlap hn i
    have ht := Finset.card_sdiff_add_card_inter B D
    change (B \ D).card + (B ∩ D).card = B.card at ht
    rw [hcard i] at ht
    simp only [windowDisagreements, window_flip]
    constructor
    · rintro ⟨ha, hb⟩
      have h₁ : (B ∩ D).card ≤ k :=
        (Finset.card_le_card (Finset.inter_subset_inter hi Finset.Subset.rfl)).trans ha
      have h₂ : (B \ D).card ≤ k :=
        (Finset.card_le_card (Finset.sdiff_subset_sdiff_left D hj)).trans hb
      omega
    · rintro ⟨ha, hb⟩
      have h₁ : (B \ D).card ≤ k :=
        (Finset.card_le_card (Finset.sdiff_subset_sdiff_left D hi)).trans ha
      have h₂ : (B ∩ D).card ≤ k :=
        (Finset.card_le_card (Finset.inter_subset_inter hj Finset.Subset.rfl)).trans hb
      omega
  have propagate (Z : Fin n → Bool)
      (h0 : windowDisagreements (arc 0 s) X Z ≤ k)
      (hstep : ∀ i : Fin n, windowDisagreements (arc i s) X Z ≤ k →
        windowDisagreements (arc (i + a) s) X Z ≤ k) :
      ∀ i : Fin n, windowDisagreements (arc i s) X Z ≤ k := by
    rintro ⟨j, hj⟩
    induction j with
    | zero => exact h0
    | succ j ih =>
      have hj' : j < n := by omega
      have he : (⟨j, hj'⟩ : Fin n) + a = ⟨j + 1, hj⟩ := by
        apply Fin.ext
        change (j + 1) % n = j + 1
        exact Nat.mod_eq_of_lt hj
      exact he ▸ hstep ⟨j, hj'⟩ (ih hj')
  rcases h 0 with h0 | h0
  · exact Or.inl (propagate Y h0 (fun i hi =>
      (h _).resolve_right (fun hj => (no_switch i).1 ⟨hi, hj⟩)))
  · exact Or.inr (propagate (flipLabels Y) h0 (fun i hi =>
      (h _).resolve_left (fun hj => (no_switch i).2 ⟨hi, hj⟩)))

private theorem sparse_single_count {n r L k : ℕ} (D : Finset (Fin n))
    (hD : ∀ i : Fin n, (arc i (min r (n - 1)) ∩ D).card ≤ k) (v : Fin n) :
    D.card * ((incident r L v).card -
      2 * k * (2 * (min r (n - 1) + 1)) ^ (L - 2)) ≤
      ((cliqueSets n r L).filter fun S => (S ∩ D).card = 1).card := by
  classical
  have : NeZero n := ⟨by have := v.isLt; omega⟩
  let s := min r (n - 1)
  let b := (2 * (s + 1)) ^ (L - 2)
  let F := (cliqueSets n r L).filter fun S => (S ∩ D).card = 1
  let G (i : Fin n) := F.filter (i ∈ ·)
  have hcover : D.biUnion G = F := by
    ext S
    simp only [Finset.mem_biUnion, G, Finset.mem_filter]
    refine ⟨fun ⟨_, _, hS, _⟩ => hS, fun hS => ?_⟩
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
    have hm : i ∈ S ∩ D := hi.symm ▸ Finset.mem_singleton_self i
    exact ⟨i, (Finset.mem_inter.mp hm).2, hS, (Finset.mem_inter.mp hm).1⟩
  have hdisj : (D : Set (Fin n)).PairwiseDisjoint G := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro S hSi hSj
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp hSi).1).2
    have hiw : i ∈ S ∩ D := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hSi).2, hi⟩
    have hjw : j ∈ S ∩ D := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hSj).2, hj⟩
    rw [hw, Finset.mem_singleton] at hiw hjw
    exact hne (hiw.trans hjw.symm)
  have hgood (i : Fin n) (hi : i ∈ D) :
      (incident r L v).card - 2 * k * b ≤ (G i).card := by
    let a : Fin n := ⟨s, by dsimp [s]; have := i.isLt; omega⟩
    let W := ((arc i s ∩ D) ∪ (arc (i - a) s ∩ D)).erase i
    let C (j : Fin n) := (cliqueSets n r L).filter (fun S => {i, j} ⊆ S)
    have hW : W.card ≤ 2 * k := by
      have h₁ : (arc i s ∩ D).card ≤ k := hD i
      have h₂ : (arc (i - a) s ∩ D).card ≤ k := hD (i - a)
      have h₃ := (Finset.card_erase_le (s := (arc i s ∩ D) ∪ (arc (i - a) s ∩ D)) (a := i)).trans
        (Finset.card_union_le _ _)
      change W.card ≤ (arc i s ∩ D).card + (arc (i - a) s ∩ D).card at h₃
      omega
    have hC (j : Fin n) (hj : j ∈ W) : (C j).card ≤ b := by
      have hne := (Finset.mem_erase.mp hj).1
      have h := contain_card_le (r := r) (L := L) (v := i) (J := {i, j}) (by simp)
      rw [Finset.card_pair (Ne.symm hne)] at h
      exact h.trans (Nat.choose_le_pow _ _)
    have hbad : incident r L i ⊆ G i ∪ W.biUnion C := by
      intro S hS
      obtain ⟨hCS, hiS⟩ := Finset.mem_filter.mp hS
      have hi' : i ∈ S ∩ D := Finset.mem_inter.mpr ⟨hiS, hi⟩
      by_cases he : (S ∩ D).card = 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hCS, he⟩, hiS⟩)
      · have hlt : ({i} : Finset (Fin n)).card < (S ∩ D).card := by
          have := Finset.card_pos.mpr ⟨i, hi'⟩
          simp only [Finset.card_singleton]
          omega
        obtain ⟨j, hj, hji⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have hne : j ≠ i := by simpa using hji
        obtain ⟨hjS, hjD⟩ := Finset.mem_inter.mp hj
        have hA := adj_mem_arcs ((mem_cliqueSets.mp hCS).2 i hiS j hjS hne.symm)
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩)
        · refine Finset.mem_erase.mpr ⟨hne, ?_⟩
          rcases Finset.mem_union.mp hA with h | h
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hjD⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hjD⟩)
        · exact Finset.mem_filter.mpr ⟨hCS, Finset.insert_subset_iff.mpr
            ⟨hiS, Finset.singleton_subset_iff.mpr hjS⟩⟩
    have hsum : (W.biUnion C).card ≤ 2 * k * b := calc
      _ ≤ ∑ j ∈ W, (C j).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ W, b := Finset.sum_le_sum hC
      _ ≤ _ := by simpa using Nat.mul_le_mul_right b hW
    have hle := (Finset.card_le_card hbad).trans (Finset.card_union_le _ _)
    rw [incident_card_eq i v] at hle
    omega
  change _ ≤ F.card
  rw [← hcover, Finset.card_biUnion hdisj]
  simpa using Finset.sum_le_sum (s := D) hgood

private theorem loss_sum_ge {n r L : ℕ} {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {T : Finset (Fin L → Fin n)}
    (hT : T ⊆ ringCliques n r L) (X Y : Fin n → Bool) :
    (((T.filter fun e => (vertices e ∩ disagreements X Y).card = 1).card : ℕ) : ℝ) *
        oneFlipLoss L p ≤ ∑ e : T, loss p (X ∘ e.1) (Y ∘ e.1) := by
  classical
  let P (e : Fin L → Fin n) := (vertices e ∩ disagreements X Y).card = 1
  let f (e : Fin L → Fin n) := loss p (X ∘ e) (Y ∘ e)
  have h (e : Fin L → Fin n) (he : e ∈ T.filter P) : f e = oneFlipLoss L p :=
    singleton_intersection_loss hp₀ hp₁ X Y ⟨e, hT (Finset.mem_filter.mp he).1⟩
      (Finset.mem_filter.mp he).2
  change ((T.filter P).card : ℝ) * oneFlipLoss L p ≤ ∑ e : T, f e.1
  change _ ≤ ∑ e ∈ T.attach, f e.1
  rw [Finset.sum_attach T]
  calc
    _ = ∑ e ∈ T.filter P, f e := by
      rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun e _ _ => loss_nonneg p _ _)

/- Local likelihood comparisons use only observations from cliques in the window. -/

private def restrictSample {E Ω : Type*} {H T : Finset E} (h : T ⊆ H)
    (z : H → Ω) (e : T) : Ω :=
  z ⟨e.1, h e.2⟩

private theorem map_restrictSample {V : Type*} {L : ℕ} {H : Finset (Fin L → V)}
    (P : (Fin L → V) → Prop) [DecidablePred P] (lam : ℝ≥0) (p : unitInterval) (X : V → Bool) :
    (lwiseLaw H lam p X).map (restrictSample (Finset.filter_subset P H)) =
      lwiseLaw (H.filter P) lam p X := by
  let μ (e : H) :=
    ((poissonSamples lam (lwiseSample p (X ∘ e.1))).map SampleList.mk).toMeasure
  let Q (e : H) := P e.1
  let f : {e : H // Q e} ≃ ↑(H.filter P) :=
    ⟨fun e => ⟨e.1.1, Finset.mem_filter.mpr ⟨e.1.2, e.2⟩⟩,
      fun e => ⟨⟨e.1, (Finset.mem_filter.mp e.2).1⟩, (Finset.mem_filter.mp e.2).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have h₁ := measurePreserving_piEquivPiSubtypeProd μ Q
  have h₂ := measurePreserving_fst (μ := Measure.pi (fun e : {e : H // Q e} => μ e.1))
    (ν := Measure.pi (fun e : {e : H // ¬Q e} => μ e.1))
  let K (e : ↑(H.filter P)) :=
    ((poissonSamples lam (lwiseSample p (X ∘ e.1))).map SampleList.mk).toMeasure
  have h₃ := measurePreserving_piCongrLeft K f
  exact (h₃.comp (h₂.comp h₁)).map_eq

private def within {n r L : ℕ} (B : Finset (Fin n)) : Finset (Fin L → Fin n) :=
  (ringCliques n r L).filter fun e => vertices e ⊆ B

private theorem within_subset {n r L : ℕ} (B : Finset (Fin n)) :
    within (r := r) (L := L) B ⊆ ringCliques n r L :=
  Finset.filter_subset _ _

private noncomputable def localScore {n r L : ℕ} (lam : ℝ≥0) (p : unitInterval)
    (B : Finset (Fin n)) (z : ringCliques n r L → SampleList (Fin L → Bool)) (X : Fin n → Bool) :
    ℝ≥0∞ :=
  lwiseLaw (within B) lam p X {restrictSample (within_subset B) z}

private theorem localScore_congr {n r L : ℕ} (lam : ℝ≥0) (p : unitInterval)
    (B : Finset (Fin n)) (z : ringCliques n r L → SampleList (Fin L → Bool))
    {X Y : Fin n → Bool} (h : ∀ v ∈ B, X v = Y v) :
    localScore lam p B z X = localScore lam p B z Y := by
  simp only [localScore, lwiseLaw_at]
  refine Finset.prod_congr rfl fun e _ => ?_
  have he : X ∘ e.1 = Y ∘ e.1 := by
    funext j
    exact h (e.1 j) ((Finset.mem_filter.mp e.2).2 (mem_vertices.mpr ⟨j, rfl⟩))
  rw [he]

private theorem compare_localScore {n r L : ℕ} (lam : ℝ≥0) (p : unitInterval)
    (B : Finset (Fin n)) (X Y : Fin n → Bool) :
    lwiseLaw (ringCliques n r L) lam p X
      {z | localScore lam p B z X ≤ localScore lam p B z Y} ≤
        ENNReal.ofReal (Real.exp (-(lam : ℝ) *
          ∑ e : within (r := r) (L := L) B, loss p (X ∘ e.1) (Y ∘ e.1))) := by
  let T := within (r := r) (L := L) B
  let M (Y : Fin n → Bool) := lwiseLaw T lam p Y
  let f := restrictSample (Ω := SampleList (Fin L → Bool)) (within_subset (r := r) (L := L) B)
  let A := {w | M X {w} ≤ M Y {w}}
  have hf : Measurable f :=
    Measurable.of_eval fun e =>
      measurable_pi_apply (⟨e.1, within_subset B e.2⟩ : ringCliques n r L)
  have hi : Function.Injective (SampleList.toList : SampleList (Fin L → Bool) → _) := by
    rintro ⟨a⟩ ⟨b⟩ h
    cases h
    rfl
  have : Countable (SampleList (Fin L → Bool)) := hi.countable
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  change lwiseLaw (ringCliques n r L) lam p X (f ⁻¹' A) ≤ _
  rw [← Measure.map_apply hf hA]
  change (lwiseLaw (ringCliques n r L) lam p X).map
    (restrictSample (Finset.filter_subset (fun e => vertices e ⊆ B) _)) A ≤ _
  rw [map_restrictSample]
  exact compare_lwiseLaw T lam p X Y

private def changeLabels {n : ℕ} (D : Finset (Fin n)) (X : Fin n → Bool) : Fin n → Bool :=
  fun v => if v ∈ D then !X v else X v

private theorem disagreements_changeLabels {n : ℕ} (D : Finset (Fin n)) (X : Fin n → Bool) :
    disagreements X (changeLabels D X) = D := by
  ext v
  by_cases hv : v ∈ D
  · cases X v <;> simp [disagreements, changeLabels, hv]
  · simp [disagreements, changeLabels, hv]

private theorem changeLabels_disagreements {n : ℕ} (X Y : Fin n → Bool) (B : Finset (Fin n))
    {v : Fin n} (hv : v ∈ B) : changeLabels (B ∩ disagreements X Y) X v = Y v := by
  cases hx : X v <;> cases hy : Y v <;> simp [disagreements, changeLabels, hv, hx, hy]

private def admissible {n r L : ℕ} (s k : ℕ) (lam : ℝ≥0) (p : unitInterval)
    (z : ringCliques n r L → SampleList (Fin L → Bool)) (X : Fin n → Bool) : Prop :=
  ∀ (i : Fin n) (Y : Fin n → Bool),
    k < windowDisagreements (arc i s) X Y →
    k < windowDisagreements (arc i s) X (flipLabels Y) →
    localScore lam p (arc i s) z Y < localScore lam p (arc i s) z X

private theorem admissible_close {n r L s k : ℕ} {lam : ℝ≥0} {p : unitInterval}
    {z : ringCliques n r L → SampleList (Fin L → Bool)} {X Y : Fin n → Bool}
    (hX : admissible s k lam p z X) (hY : admissible s k lam p z Y) (i : Fin n) :
    windowDisagreements (arc i s) X Y ≤ k ∨
      windowDisagreements (arc i s) X (flipLabels Y) ≤ k := by
  by_contra! ⟨h₁, h₂⟩
  exact (hX i Y h₁ h₂).not_gt
    (hY i X (by rwa [← window_symm _ X Y]) (by rwa [← window_flip_symm _ X Y]))

/- Among the labellings that survive the local comparisons, maximize the global likelihood. -/

private theorem choose_estimator {n r L : ℕ} (s k : ℕ) (lam : ℝ≥0) (p : unitInterval) :
    ∃ ψ : (ringCliques n r L → SampleList (Fin L → Bool)) → Fin n → Bool,
      ∀ z X, admissible s k lam p z X →
      admissible s k lam p z (ψ z) ∧
        lwiseLaw (ringCliques n r L) lam p X {z} ≤
          lwiseLaw (ringCliques n r L) lam p (ψ z) {z} := by
  classical
  have h (z : ringCliques n r L → SampleList (Fin L → Bool)) :
      ∃ Y : Fin n → Bool, ∀ X, admissible s k lam p z X →
        admissible s k lam p z Y ∧
          lwiseLaw (ringCliques n r L) lam p X {z} ≤
            lwiseLaw (ringCliques n r L) lam p Y {z} := by
    let S := Finset.univ.filter (admissible s k lam p z)
    by_cases hS : S.Nonempty
    · obtain ⟨Y, hY, hm⟩ := S.exists_max_image
        (fun Y => lwiseLaw (ringCliques n r L) lam p Y {z}) hS
      exact ⟨Y, fun X hX => ⟨(Finset.mem_filter.mp hY).2, hm X (by simp [S, hX])⟩⟩
    · exact ⟨fun _ => false, fun X hX => False.elim (hS ⟨X, by simp [S, hX]⟩)⟩
  choose ψ hψ using h
  exact ⟨ψ, hψ⟩

private theorem local_error {n r L k : ℕ} (hn : 2 ≤ n)
    (lam : ℝ≥0) (p : unitInterval) (X : Fin n → Bool) (δ : ℝ)
    (hbound : ∀ (i : Fin n) (D : Finset (Fin n)), D ⊆ arc i (min r (n - 1)) → k < D.card →
      k < (arc i (min r (n - 1)) \ D).card →
      δ ≤ (lam : ℝ) * ∑ e : within (r := r) (L := L) (arc i (min r (n - 1))),
        loss p (X ∘ e.1) (changeLabels D X ∘ e.1)) :
    lwiseLaw (ringCliques n r L) lam p X
      {z | ¬admissible (min r (n - 1)) k lam p z X} ≤
        n * 2 ^ (min r (n - 1) + 1) * ENNReal.ofReal (Real.exp (-δ)) := by
  classical
  let s := min r (n - 1)
  let B (i : Fin n) := arc i s
  let S (i : Fin n) := (B i).powerset.filter fun D => k < D.card ∧ k < (B i \ D).card
  let A (i : Fin n) (D : Finset (Fin n)) :=
    {z : ringCliques n r L → SampleList (Fin L → Bool) |
      localScore lam p (B i) z X ≤ localScore lam p (B i) z (changeLabels D X)}
  let μ := lwiseLaw (ringCliques n r L) lam p X
  have hsub : {z | ¬admissible s k lam p z X} ⊆ ⋃ i : Fin n, ⋃ D ∈ S i, A i D := by
    intro z hz
    simp only [Set.mem_ofPred_eq, admissible, not_forall, not_lt] at hz
    obtain ⟨i, Y, hXY, hXY', hscore⟩ := hz
    let D := B i ∩ disagreements X Y
    have hD : D ⊆ B i := Finset.inter_subset_left
    have hDD : B i \ D = B i \ disagreements X Y := by
      ext v
      simp [D]
    have hS : D ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hD, hXY,
      by rwa [hDD, ← window_flip]⟩
    have hloc := localScore_congr lam p (B i) z
      (fun _ hv => changeLabels_disagreements X Y (B i) hv)
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨D, Set.mem_iUnion.mpr ⟨hS, ?_⟩⟩⟩
    change localScore lam p (B i) z X ≤ localScore lam p (B i) z (changeLabels D X)
    exact hscore.trans_eq hloc.symm
  have hS (i : Fin n) : (S i).card ≤ 2 ^ (s + 1) := by
    apply (Finset.card_filter_le _ _).trans
    rw [Finset.card_powerset, arc_card i (by dsimp [s]; omega)]
  have hterm (i : Fin n) (D : Finset (Fin n)) (hD : D ∈ S i) :
      μ (A i D) ≤ ENNReal.ofReal (Real.exp (-δ)) := by
    obtain ⟨hDS, hk₁, hk₂⟩ := Finset.mem_filter.mp hD
    refine (compare_localScore lam p (B i) X (changeLabels D X)).trans ?_
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    have ht := hbound i D (Finset.mem_powerset.mp hDS) hk₁ hk₂
    rwa [neg_mul, neg_le_neg_iff]
  calc
    μ _ ≤ μ (⋃ i : Fin n, ⋃ D ∈ S i, A i D) := measure_mono hsub
    _ ≤ ∑ i : Fin n, μ (⋃ D ∈ S i, A i D) := by
      simpa only [tsum_fintype] using
        (measure_iUnion_le (μ := μ) fun i : Fin n => ⋃ D ∈ S i, A i D)
    _ ≤ ∑ _i : Fin n, (2 : ℝ≥0∞) ^ (s + 1) * ENNReal.ofReal (Real.exp (-δ)) := by
      refine Finset.sum_le_sum fun i _ => (measure_biUnion_finset_le _ _).trans ?_
      calc
        _ ≤ ∑ _D ∈ S i, ENNReal.ofReal (Real.exp (-δ)) :=
          Finset.sum_le_sum fun D hD => hterm i D hD
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hle : ((S i).card : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (s + 1) := by
            exact_mod_cast hS i
          exact mul_le_mul_left hle _
    _ = _ := by simp [s, nsmul_eq_mul, mul_assoc]

private theorem sum_nonempty_powerset_pow_le {n : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    (∑ D ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅, a ^ D.card) ≤
      Real.exp (n * a) - 1 := by
  classical
  let U : Finset (Fin n) := Finset.univ
  have he : (∑ D ∈ U.powerset, a ^ D.card) = (a + 1) ^ n := by
    simpa [U] using Finset.sum_pow_mul_eq_add_pow a 1 U
  have hsplit := Finset.sum_erase_add (s := U.powerset) (f := fun D => a ^ D.card)
    (Finset.empty_mem_powerset U)
  simp only [Finset.card_empty, pow_zero, he] at hsplit
  have hpow : (a + 1) ^ n ≤ Real.exp (n * a) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp a) n
  change _ ≤ _
  linarith

private theorem error_bound {n r L k : ℕ} (hn : 2 ≤ n) (hk : 2 * k < min r (n - 1))
    (lam : ℝ≥0) (p : unitInterval) (δ a : ℝ) (ha : 0 ≤ a)
    (hlocal : ∀ (X : Fin n → Bool) (i : Fin n) (D : Finset (Fin n)),
      D ⊆ arc i (min r (n - 1)) → k < D.card → k < (arc i (min r (n - 1)) \ D).card →
      δ ≤ (lam : ℝ) * ∑ e : within (r := r) (L := L) (arc i (min r (n - 1))),
        loss p (X ∘ e.1) (changeLabels D X ∘ e.1))
    (hglobal : ∀ (X : Fin n → Bool) (D : Finset (Fin n)),
      (∀ i : Fin n, (arc i (min r (n - 1)) ∩ D).card ≤ k) →
      Real.exp (-(lam : ℝ) * ∑ e : ringCliques n r L,
        loss p (X ∘ e.1) (changeLabels D X ∘ e.1)) ≤ a ^ D.card)
    (ψ : (ringCliques n r L → SampleList (Fin L → Bool)) → Fin n → Bool)
    (hψ : ∀ z X, admissible (min r (n - 1)) k lam p z X →
      admissible (min r (n - 1)) k lam p z (ψ z) ∧
        lwiseLaw (ringCliques n r L) lam p X {z} ≤ lwiseLaw (ringCliques n r L) lam p (ψ z) {z}) :
    worstCaseError (lwiseLaw (ringCliques n r L) lam p) ψ ≤
      n * 2 ^ (min r (n - 1) + 1) * Real.exp (-δ) + (Real.exp (n * a) - 1) := by
  classical
  apply ciSup_le
  intro X
  let s := min r (n - 1)
  let μ := lwiseLaw (ringCliques n r L) lam p X
  let A := {z : ringCliques n r L → SampleList (Fin L → Bool) |
    ¬admissible s k lam p z X}
  let S := ((Finset.univ : Finset (Fin n)).powerset.erase ∅).filter fun D =>
    ∀ i : Fin n, (arc i s ∩ D).card ≤ k
  let C (D : Finset (Fin n)) :=
    {z | μ {z} ≤ lwiseLaw (ringCliques n r L) lam p (changeLabels D X) {z}}
  have hsub : {z | ¬ RecoversUpToFlip X (ψ z)} ⊆ A ∪ ⋃ D ∈ S, C D := by
    intro z hz
    by_cases hX : admissible s k lam p z X
    · right
      have hY := hψ z X hX
      have hsn : min r (n - 1) < n := by omega
      have hh := consistent_orientation hn hsn hk X (ψ z)
        (admissible_close hX hY.1)
      have hcandidate : ∃ Y, (∀ i : Fin n, windowDisagreements (arc i s) X Y ≤ k) ∧
          Y ≠ X ∧ μ {z} ≤ lwiseLaw (ringCliques n r L) lam p Y {z} := by
        rcases hh with h | h
        · exact ⟨ψ z, h, fun he => hz (Or.inl he), hY.2⟩
        · refine ⟨flipLabels (ψ z), h, ?_, ?_⟩
          · intro he
            exact hz (Or.inr (by rw [← he, flipLabels_flipLabels]))
          · simpa only [lwiseLaw_flipLabels] using hY.2
      obtain ⟨Y, hY, hne, hcmp⟩ := hcandidate
      let D := disagreements X Y
      have he : changeLabels D X = Y := by
        funext v
        simpa using changeLabels_disagreements X Y Finset.univ (Finset.mem_univ v)
      have hD : D ≠ ∅ := by
        intro hd
        apply hne
        rw [← he, hd]
        funext v
        simp [changeLabels]
      have hm : D ∈ S := Finset.mem_filter.mpr ⟨by simp [hD], hY⟩
      exact Set.mem_iUnion.mpr ⟨D, Set.mem_iUnion.mpr
        ⟨hm, by simpa only [C, he, Set.mem_ofPred_eq] using hcmp⟩⟩
    · exact Or.inl hX
  have hC : μ (⋃ D ∈ S, C D) ≤ ENNReal.ofReal (Real.exp (n * a) - 1) := calc
    _ ≤ ∑ D ∈ S, μ (C D) := measure_biUnion_finset_le _ _
    _ ≤ ∑ D ∈ S, ENNReal.ofReal (a ^ D.card) := by
      refine Finset.sum_le_sum fun D hD => (compare_lwiseLaw _ _ _ _ _).trans ?_
      exact ENNReal.ofReal_le_ofReal (hglobal X D (Finset.mem_filter.mp hD).2)
    _ ≤ ∑ D ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅, ENNReal.ofReal (a ^ D.card) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal (sum_nonempty_powerset_pow_le ha)
  have hA := local_error (r := r) (L := L) hn lam p X δ (hlocal X)
  have hAj : 0 ≤ (n : ℝ) * 2 ^ (s + 1) * Real.exp (-δ) := by positivity
  have hCj : 0 ≤ Real.exp (n * a) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hle := ((measure_mono hsub).trans (measure_union_le A _)).trans (add_le_add hA hC)
  change (μ {z | ¬ RecoversUpToFlip X (ψ z)}).toReal ≤ _
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg hAj hCj))
  rw [ENNReal.ofReal_add hAj hCj, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  simpa using hle

private theorem binomial_lower (u m j : ℕ) (h : u ≤ 4 * (m + 1 - j)) :
    (u : ℝ) ^ j / (4 ^ j * j.factorial) ≤ m.choose j := by
  have hu : (u : ℝ) / 4 ≤ ((m + 1 - j : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    exact_mod_cast (by simpa [mul_comm] using h : u ≤ (m + 1 - j) * 4)
  rw [← div_div, ← div_pow]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu _) (by positivity)).trans
    (Nat.pow_le_choose (α := ℝ) j m)

private theorem degree_rate {n r L : ℕ} {ε : ℝ} (hL : 2 ≤ L) (v : Fin n)
    (lam : ℝ≥0) (p : unitInterval) (hq : 0 < oneFlipLoss L p)
    (hm : (1 + ε) * lwiseThreshold n L p ≤ lwiseSampleSize (ringCliques n r L) lam) :
    (1 + ε) * Real.log n ≤ (lam : ℝ) * oneFlipLoss L p * (incident r L v).card := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt v.isLt)
  have hL' : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hd : (n : ℝ) * (incident r L v).card = (L : ℝ) * (ringCliques n r L).card := by
    exact_mod_cast (degree_sum (r := r) (L := L) v)
  change (1 + ε) * (n * Real.log n / (L * oneFlipLoss L p)) ≤
    (lam : ℝ) * (ringCliques n r L).card at hm
  rw [← mul_div_assoc, div_le_iff₀ (mul_pos hL' hq)] at hm
  apply (mul_le_mul_iff_left₀ hn).mp
  calc
    ((1 + ε) * Real.log n) * n = (1 + ε) * (n * Real.log n) := by ring
    _ ≤ ((lam : ℝ) * (ringCliques n r L).card) * (L * oneFlipLoss L p) := hm
    _ = ((lam : ℝ) * oneFlipLoss L p) * ((L : ℝ) * (ringCliques n r L).card) := by ring
    _ = ((lam : ℝ) * oneFlipLoss L p * (incident r L v).card) * n := by rw [← hd]; ring

private theorem window_energy {n r L : ℕ} (hL : 2 ≤ L) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (hq : 0 < oneFlipLoss L p)
    {B D : Finset (Fin n)} (hD : D ⊆ B)
    (hB : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → (ringGraph n r).Adj i j) (X : Fin n → Bool) :
    (min D.card (B \ D).card : ℕ) * ((max D.card (B \ D).card).choose (L - 1) : ℝ) *
        oneFlipLoss L p ≤
      ∑ e : within (r := r) (L := L) B, loss p (X ∘ e.1) (changeLabels D X ∘ e.1) := by
  classical
  have hsmall (E : Finset (Fin n)) (hE : E ⊆ B) :
      (E.card : ℝ) * ((B \ E).card.choose (L - 1) : ℝ) * oneFlipLoss L p ≤
        ∑ e : within (r := r) (L := L) B, loss p (X ∘ e.1) (changeLabels E X ∘ e.1) := by
    have hc := card_oneIntersection_ge (r := r) (L := L) (by omega) B E hB
    rw [Finset.inter_eq_right.mpr hE, ← cards_cliqueSets] at hc
    have hs := loss_sum_ge hp₀ hp₁ (within_subset (r := r) (L := L) B) X (changeLabels E X)
    rw [disagreements_changeLabels] at hs
    apply le_trans ?_ hs
    apply mul_le_mul_of_nonneg_right _ hq.le
    exact_mod_cast (by simpa only [within, Finset.filter_filter, and_comm] using hc :
      E.card * ((B \ E).card.choose (L - 1)) ≤
        ((within (r := r) (L := L) B).filter fun e => (vertices e ∩ E).card = 1).card)
  rcases le_total D.card (B \ D).card with h | h
  · simpa only [min_eq_left h, max_eq_right h] using hsmall D hD
  · rw [min_eq_right h, max_eq_left h]
    have hsub : B \ (B \ D) = D := by
      ext v
      simp only [Finset.mem_sdiff, not_and, not_not]
      by_cases hv : v ∈ D
      · simp [hv, hD hv]
      · simp [hv]
    have hb := hsmall (B \ D) Finset.sdiff_subset
    rw [hsub] at hb
    apply hb.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun e _ => ?_
    have he : changeLabels (B \ D) X ∘ e.1 = flipLabels (changeLabels D X ∘ e.1) := by
      funext j
      have hmem : e.1 j ∈ B := (Finset.mem_filter.mp e.2).2 (mem_vertices.mpr ⟨j, rfl⟩)
      by_cases hj : e.1 j ∈ D <;> simp [Function.comp_apply, changeLabels, flipLabels, hmem, hj]
    simp only [he, loss, lwiseSample_flipLabels]

private theorem eventually_ring_span {c : ℝ} (hc : 0 < c) (r : ℕ → ℕ)
    (hr : ∀ᶠ n : ℕ in atTop, c * Real.log n ^ 3 ≤ r n) :
    Tendsto (fun n => min (r n) (n - 1)) atTop atTop := by
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => c * Real.log n ^ 3) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp hl).const_mul_atTop hc
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hr, ht.eventually_ge_atTop (b : ℝ), eventually_ge_atTop (b + 1)] with n h hn hbn
  exact Nat.le_min.mpr ⟨by exact_mod_cast hn.trans h, by omega⟩

private theorem local_term_tendsto (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n : ℕ => (n : ℝ) * 2 ^ u n * Real.exp (-(C * u n * Real.log n))) atTop
      (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu' : Tendsto (fun n => (u n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hu
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlog))
  filter_upwards [((hlog.const_mul_atTop (half_pos hC)).eventually_ge_atTop (Real.log 2)),
    (hu'.const_mul_atTop (half_pos hC)).eventually_ge_atTop 2, eventually_ge_atTop 1]
    with n hn hu h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h1)
  have hpow : (2 : ℝ) ^ u n = Real.exp (u n * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  calc
    (n : ℝ) * 2 ^ u n * Real.exp (-(C * u n * Real.log n)) =
        Real.exp (Real.log n + u n * Real.log 2 - C * u n * Real.log n) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hn', ← hpow]
    _ ≤ Real.exp (-Real.log n) := by
      apply Real.exp_le_exp.mpr
      change Real.log 2 ≤ C / 2 * Real.log n at hn
      linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (u n)),
        mul_le_mul_of_nonneg_right hu hlogn]

private theorem sparse_term_tendsto {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => Real.exp (n * Real.exp (-(1 + η) * Real.log n)) - 1)
      atTop (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(1 + η) * Real.log n))
      atTop (𝓝 0) := by
    apply (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hlog.const_mul_atTop hη))).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    calc
      Real.exp (-(η * Real.log n)) = Real.exp (Real.log n + -(1 + η) * Real.log n) := by
        congr 1
        ring
      _ = _ := by rw [Real.exp_add, Real.exp_log hn']
  simpa using (Real.continuous_exp.continuousAt.tendsto.comp hlim).sub_const 1

/-- **Achievability of the information limit for `L`-wise samples on rings.** Fix `L ≥ 2`, a
per-vertex error rate `p` with `0 < p < 1/2`, `ε > 0`, `c > 0`, locality radii `r n` and sampling
rates `λ n ≥ 0`, and take as hyperedges the `L`-cliques `ringCliques n (r n) L` of the ring. If
eventually `r n ≥ c (log n) ^ 3` and the expected sample size `m = λ |H|` is at least
`(1 + ε) m*`, with `m* = lwiseThreshold n L p`, then there are estimators `ψ n` whose worst-case
error probability `P_e(ψ n)` tends to `0`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 4.2, equations (13)–(14), and Theorem 5, achievability part. -/
public theorem ringCliques_exists_worstCaseError_tendsto_zero {L : ℕ} (hL : 2 ≤ L)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) {ε : ℝ} (hε : 0 < ε)
    {c : ℝ} (hc : 0 < c) (r : ℕ → ℕ) (lam : ℕ → ℝ≥0)
    (hr : ∀ᶠ n : ℕ in atTop, c * Real.log n ^ 3 ≤ r n)
    (hm : ∀ᶠ n in atTop, (1 + ε) * lwiseThreshold n L p ≤
      lwiseSampleSize (ringCliques n (r n) L) (lam n)) :
    ∃ ψ : ∀ n : ℕ, (ringCliques n (r n) L → SampleList (Fin L → Bool)) → Fin n → Bool,
      Tendsto (fun n => worstCaseError (lwiseLaw (ringCliques n (r n) L) (lam n) p) (ψ n))
        atTop (𝓝 0)
    := by
  classical
  let A : ℝ := 4 ^ (L - 1) * (L - 1).factorial
  let B : ℝ := 2 ^ (L - 2)
  let C : ℝ := 2 ^ (L - 1)
  let η : ℝ := ε / (2 * (1 + ε))
  let δ : ℝ := min (1 / 16) (η / (2 * A * B))
  let s (n : ℕ) := min (r n) (n - 1)
  let u (n : ℕ) := s n + 1
  let k (n : ℕ) := ⌊δ * u n⌋₊
  let a (n : ℕ) := Real.exp (-(1 + ε / 2) * Real.log n)
  let Λ (n : ℕ) := (δ / (A * C)) * u n * Real.log n
  let q := oneFlipLoss L p
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hη₀ : 0 < η := by dsimp [η]; positivity
  have hη₁ : η < 1 := by
    dsimp [η]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hη : (1 - η) * (1 + ε) = 1 + ε / 2 := by
    dsimp [η]
    field_simp [show 1 + ε ≠ 0 by positivity]
    ring
  have hδ₀ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1 / 16 := min_le_left _ _
  have hδ₂ : 2 * δ * A * B ≤ η := by
    have ht : δ ≤ η / (2 * A * B) := min_le_right _ _
    have he := (le_div_iff₀ (by positivity : 0 < 2 * A * B)).mp ht
    linarith
  have hp₂ : (p : ℝ) < 1 := by linarith
  have hq : 0 < q := oneFlipLoss_pos hL hp₀ hp₁
  have hs := eventually_ring_span hc r hr
  have hu : Tendsto u atTop atTop := tendsto_atTop_mono (fun n => Nat.le_succ _) hs
  have hk (n : ℕ) : (k n : ℝ) ≤ δ * u n := Nat.floor_le (by positivity)
  choose ψ hψ using fun n => choose_estimator (n := n) (r := r n) (L := L)
    (s n) (k n) (lam n) p
  refine ⟨ψ, ?_⟩
  have hlim := (local_term_tendsto u hu (div_pos hδ₀ (mul_pos hA hC))).add
    (sparse_term_tendsto (half_pos hε))
  apply squeeze_zero' (Eventually.of_forall fun n =>
    (worstCaseError_mem_Icc (ψ n)).1) ?_ (by simpa only [zero_add] using hlim)
  filter_upwards [hm, eventually_ge_atTop (2 : ℕ), hu.eventually_ge_atTop (4 * L)]
    with n hmn hn huL
  let v : Fin n := ⟨0, by omega⟩
  let d := (incident (r n) L v).card
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have heu : u n = s n + 1 := rfl
  have hus : s n < n := by dsimp [s]; omega
  have hks : 2 * k n < s n := by
    have hh := mul_le_mul_of_nonneg_right hδ₁ (Nat.cast_nonneg (u n))
    have hu' : (4 : ℝ) ≤ u n := by exact_mod_cast (by omega : 4 ≤ u n)
    have hcast : (u n : ℝ) = (s n : ℝ) + 1 := by exact_mod_cast heu
    exact_mod_cast (by linarith [hk n] : (2 : ℝ) * k n < s n)
  have hrate : (1 + ε) * Real.log n ≤ (lam n : ℝ) * q * d :=
    degree_rate hL v (lam n) p hq hmn
  have hdlo : (u n : ℝ) ^ (L - 1) / A ≤ d :=
    (binomial_lower (u n) (s n) (L - 1) (by omega)).trans
      (by exact_mod_cast incident_card_lower (r := r n) (L := L) (by omega) v)
  have hdhi : (d : ℝ) ≤ C * (u n : ℝ) ^ (L - 1) := by
    dsimp only [C]
    rw [← mul_pow]
    exact_mod_cast incident_card_upper (r := r n) (L := L) v
  have hrlo : Real.log n ≤ (lam n : ℝ) * q * (C * (u n : ℝ) ^ (L - 1)) := calc
    _ ≤ (1 + ε) * Real.log n := by nlinarith
    _ ≤ (lam n : ℝ) * q * d := hrate
    _ ≤ _ := mul_le_mul_of_nonneg_left hdhi (by positivity)
  refine error_bound hn hks (lam n) p (Λ n) (a n) (Real.exp_pos _).le ?_ ?_ (ψ n) (hψ n)
  · intro X i D hD hkD hkD'
    let W := arc i (s n)
    let b := min D.card (W \ D).card
    let m := max D.card (W \ D).card
    have hW : W.card = u n := arc_card i hus
    have hbm : b + m = u n := by
      calc
        b + m = D.card + (W \ D).card := min_add_max _ _
        _ = W.card := (add_comm _ _).trans (Finset.card_sdiff_add_card_eq_card hD)
        _ = u n := hW
    have hmax : u n ≤ 4 * (m + 1 - (L - 1)) := by
      have hle : b ≤ m := (min_le_left _ _).trans (le_max_left _ _)
      omega
    have hbin : (u n : ℝ) ^ (L - 1) / A ≤ (m.choose (L - 1) : ℝ) :=
      binomial_lower _ _ _ hmax
    have hsmall : δ * u n ≤ b := by
      have hb : k n < b := Nat.lt_min.mpr ⟨hkD, hkD'⟩
      exact ((Nat.floor_lt (by positivity)).mp hb).le
    have henergy := window_energy (r := r n) hL hp₀ hp₂ hq hD
      (fun j hj j' hj' hne => arc_adj (min_le_left _ _) hj hj' hne) X
    calc
      Λ n ≤ (δ / (A * C)) * u n * ((lam n : ℝ) * q * (C * (u n : ℝ) ^ (L - 1))) :=
        mul_le_mul_of_nonneg_left hrlo (by positivity)
      _ = (lam n : ℝ) * (δ * u n * ((u n : ℝ) ^ (L - 1) / A) * q) := by
        field_simp [hA.ne', hC.ne']
      _ ≤ (lam n : ℝ) * ((b : ℝ) * (m.choose (L - 1) : ℝ) * q) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left henergy (by positivity)
  · intro X D hD
    let t := 2 * k n * (2 * u n) ^ (L - 2)
    have ht : (t : ℝ) ≤ η * d := calc
      _ = 2 * (k n : ℝ) * (B * (u n : ℝ) ^ (L - 2)) := by
        dsimp only [t, B]
        push_cast
        rw [mul_pow]
      _ ≤ 2 * (δ * u n) * (B * (u n : ℝ) ^ (L - 2)) := by gcongr; exact hk n
      _ = (2 * δ * A * B) * ((u n : ℝ) ^ (L - 1) / A) := by
        have he : L - 1 = L - 2 + 1 := by omega
        rw [he, pow_succ]
        field_simp [hA.ne']
      _ ≤ η * d := by gcongr
    have htd : t ≤ d := by
      exact_mod_cast ht.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hη₁.le)
    have hgood : ((D.card : ℝ) * ((1 - η) * d)) ≤
        (((ringCliques n (r n) L).filter fun e => (vertices e ∩ D).card = 1).card : ℕ) := by
      have hc := sparse_single_count (r := r n) (L := L) D hD v
      rw [← cards_cliqueSets] at hc
      have hh : (D.card : ℝ) * (d - t) ≤
          (((ringCliques n (r n) L).filter fun e => (vertices e ∩ D).card = 1).card : ℕ) := by
        rw [← Nat.cast_sub htd, ← Nat.cast_mul]
        exact_mod_cast hc
      exact (mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)).trans hh
    have hE := loss_sum_ge (r := r n) hp₀ hp₂ (Finset.Subset.rfl (s := ringCliques n (r n) L)) X
      (changeLabels D X)
    rw [disagreements_changeLabels] at hE
    change Real.exp _ ≤ Real.exp (-(1 + ε / 2) * Real.log n) ^ D.card
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    suffices h : (D.card : ℝ) * ((1 + ε / 2) * Real.log n) ≤
        (lam n : ℝ) * ∑ e : ringCliques n (r n) L,
          loss p (X ∘ e.1) (changeLabels D X ∘ e.1) by
      linarith only [h]
    calc
      (D.card : ℝ) * ((1 + ε / 2) * Real.log n) =
          D.card * ((1 - η) * ((1 + ε) * Real.log n)) := by rw [← hη]; ring
      _ ≤ D.card * ((1 - η) * ((lam n : ℝ) * q * d)) := by gcongr
      _ = (lam n : ℝ) * ((D.card : ℝ) * ((1 - η) * d) * q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hgood hq.le).trans hE) (by positivity)

end WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted

end
