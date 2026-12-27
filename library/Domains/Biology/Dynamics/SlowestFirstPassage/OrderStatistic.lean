/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Sort
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib

/-!
# Order statistics of the slowest first-passage times

The `(k + 1)`-st slowest of `N` observations, its description by the number of observations
above a threshold, its measurability, and its binomial distribution function for independent,
identically distributed observations.
-/

@[expose] public section

namespace WantedExt.Biology.SlowestFirstPassageWanted

open MeasureTheory ProbabilityTheory

/-- For `k < N`, the `(k+1)`-st slowest of the first `N` observations,
namely the ascending order statistic `T_{N-k,N}`. For `k ≥ N` the value is zero.
The sample indices `0, …, N-1` correspond to the searchers `1, …, N`. -/
noncomputable def slowestOrderStatistic {Ω : Type*} (τ : ℕ → Ω → ℝ)
    (k N : ℕ) (ω : Ω) : ℝ :=
  (((List.range N).map (fun i => τ i ω)).mergeSort
    (fun x y => decide (y ≤ x))).getD k 0

private lemma getElem_le_iff_countP {t : ℝ} :
    ∀ (L : List ℝ), L.Pairwise (fun a b => b ≤ a) → ∀ (k : ℕ) (hk : k < L.length),
      (L[k] ≤ t ↔ L.countP (fun x => decide (t < x)) ≤ k)
  | [], _, k, hk => absurd hk (Nat.not_lt_zero _)
  | a :: L, h, k, hk => by
    rw [List.pairwise_cons] at h
    obtain ⟨ha, hL⟩ := h
    rw [List.countP_cons]
    have hzero : a ≤ t → L.countP (fun x => decide (t < x)) = 0 := by
      intro hat
      rw [List.countP_eq_zero]
      intro x hx
      simpa using (ha x hx).trans hat
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero]
      by_cases hat : a ≤ t
      · simp [hat, hzero hat, not_lt.mpr hat]
      · have : t < a := lt_of_not_ge hat
        simp [hat, this]
    | succ k =>
      simp only [List.getElem_cons_succ]
      have ih := getElem_le_iff_countP (t := t) L hL k (by simpa using hk)
      by_cases hat : a ≤ t
      · simp only [hzero hat, not_lt.mpr hat, decide_false, Bool.false_eq_true, ite_false]
        exact iff_of_true ((ha _ (List.getElem_mem _)).trans hat) (Nat.zero_le _)
      · have : t < a := lt_of_not_ge hat
        simp [this, ih]

private lemma pairwise_sort (l : List ℝ) :
    (l.mergeSort (fun x y => decide (y ≤ x))).Pairwise (fun a b => b ≤ a) := by
  have := List.pairwise_mergeSort (le := fun x y : ℝ => decide (y ≤ x))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; linarith)
    (fun a b => by simpa using le_total b a) l
  exact this.imp (fun h => by simpa using h)

theorem slowestOrderStatistic_le_iff {Ω : Type*} (τ : ℕ → Ω → ℝ) {k N : ℕ} (hk : k < N)
    (ω : Ω) (t : ℝ) :
    slowestOrderStatistic τ k N ω ≤ t ↔
      ((Finset.range N).filter (fun i => t < τ i ω)).card ≤ k := by
  set L := ((List.range N).map (fun i => τ i ω)).mergeSort (fun x y => decide (y ≤ x))
  have hkL : k < L.length := by simpa [L, List.length_mergeSort] using hk
  have hget : slowestOrderStatistic τ k N ω = L[k] := (List.getElem_eq_getD 0).symm
  rw [hget, getElem_le_iff_countP L (pairwise_sort _) k hkL]
  have hcount : L.countP (fun x => decide (t < x)) =
      ((Finset.range N).filter (fun i => t < τ i ω)).card := by
    rw [(List.mergeSort_perm _ _).countP_eq, List.countP_map, List.countP_eq_length_filter]
    rfl
  rw [hcount]

theorem slowestOrderStatistic_antitone {Ω : Type*} (τ : ℕ → Ω → ℝ) {j k N : ℕ} (hjk : j ≤ k)
    (hk : k < N) (ω : Ω) :
    slowestOrderStatistic τ k N ω ≤ slowestOrderStatistic τ j N ω := by
  have hj : j < N := lt_of_le_of_lt hjk hk
  rw [slowestOrderStatistic_le_iff τ hk]
  exact ((slowestOrderStatistic_le_iff τ hj ω _).1 le_rfl).trans hjk

theorem measurable_slowestOrderStatistic {Ω : Type*} [MeasurableSpace Ω] {τ : ℕ → Ω → ℝ}
    (hτ : ∀ i, Measurable (τ i)) (k N : ℕ) : Measurable (slowestOrderStatistic τ k N) := by
  rcases lt_or_ge k N with hk | hk
  · refine measurable_of_Iic fun t => ?_
    have hset : slowestOrderStatistic τ k N ⁻¹' Set.Iic t =
        {ω | ((Finset.range N).filter (fun i => t < τ i ω)).card ≤ k} := by
      ext ω
      exact slowestOrderStatistic_le_iff τ hk ω t
    rw [hset]
    have hmeas : Measurable fun ω => ((Finset.range N).filter (fun i => t < τ i ω)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.measurable_sum _ fun i _ =>
        Measurable.ite (measurableSet_lt measurable_const (hτ i)) measurable_const
          measurable_const
    exact hmeas (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | n ≤ k})
  · have : slowestOrderStatistic τ k N = fun _ => 0 := by
      funext ω
      unfold slowestOrderStatistic
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hk)]
      rfl
    rw [this]
    exact measurable_const

theorem slowestOrderStatistic_cdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τ : ℕ → Ω → ℝ) (hτ : ∀ i, Measurable (τ i))
    (hindep : iIndepFun τ P) (hident : ∀ i, IdentDistrib (τ i) (τ 0) P P) {N k : ℕ}
    (hk : k < N) (t : ℝ) :
    (P {ω | slowestOrderStatistic τ k N ω ≤ t}).toReal =
      ∑ i ∈ Finset.range (k + 1), (N.choose i : ℝ) *
        (1 - (P {ω | t < τ 0 ω}).toReal) ^ (N - i) * (P {ω | t < τ 0 ω}).toReal ^ i := by
  classical
  set s : ENNReal := P {ω | t < τ 0 ω}
  let F : Ω → Finset ℕ := fun ω => (Finset.range N).filter (fun i => t < τ i ω)
  let U : Finset ℕ → ℕ → Set ℝ := fun A i => if i ∈ A then Set.Ioi t else Set.Iic t
  have hU : ∀ A i, MeasurableSet (U A i) := by
    intro A i
    by_cases h : i ∈ A
    · simp only [U, h, ite_true]; exact measurableSet_Ioi
    · simp only [U, h, ite_false]; exact measurableSet_Iic
  have hFset : ∀ A ⊆ Finset.range N,
      {ω | F ω = A} = ⋂ i ∈ Finset.range N, τ i ⁻¹' U A i := by
    intro A hA
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro hF i hi
      by_cases hiA : i ∈ A
      · simp only [U, hiA, ite_true, Set.mem_Ioi]
        rw [← hF] at hiA
        exact (Finset.mem_filter.1 hiA).2
      · simp only [U, hiA, ite_false, Set.mem_Iic]
        rw [← hF] at hiA
        simp only [F, Finset.mem_filter, hi, true_and, not_lt] at hiA
        exact hiA
    · intro h
      ext i
      simp only [F, Finset.mem_filter]
      constructor
      · rintro ⟨hi, hlt⟩
        by_contra hiA
        have := h i hi
        simp only [U, hiA, ite_false, Set.mem_Iic] at this
        linarith
      · intro hiA
        have hi := hA hiA
        have := h i hi
        simp only [U, hiA, ite_true, Set.mem_Ioi] at this
        exact ⟨hi, this⟩
  have hprob_lt : ∀ i, P {ω | t < τ i ω} = s := fun i =>
    (hident i).measure_mem_eq measurableSet_Ioi
  have hprob_le : ∀ i, P {ω | τ i ω ≤ t} = 1 - s := by
    intro i
    have : {ω | τ i ω ≤ t} = {ω | t < τ i ω}ᶜ := by ext ω; simp
    rw [this, prob_compl_eq_one_sub (measurableSet_lt measurable_const (hτ i)), hprob_lt]
  have hFA : ∀ A ⊆ Finset.range N, P {ω | F ω = A} = s ^ A.card * (1 - s) ^ (N - A.card) := by
    intro A hA
    rw [hFset A hA, hindep.measure_inter_preimage_eq_mul _ (fun i _ => hU A i)]
    have : ∀ i, P (τ i ⁻¹' U A i) = if i ∈ A then s else 1 - s := by
      intro i
      by_cases h : i ∈ A
      · simp only [U, h, ite_true]; exact hprob_lt i
      · simp only [U, h, ite_false]; exact hprob_le i
    simp_rw [this]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.range N).filter (· ∈ A) = A := by
      ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hA h, h⟩⟩
    have h2 : ((Finset.range N).filter (· ∉ A)).card = N - A.card := by
      rw [Finset.filter_not, h1, Finset.card_sdiff_of_subset hA, Finset.card_range]
    rw [h1, h2]
  set T := (Finset.range N).powerset.filter (fun A => A.card ≤ k)
  have hTsub : ∀ A ∈ T, A ⊆ Finset.range N := fun A hA =>
    Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1
  have hset : {ω | slowestOrderStatistic τ k N ω ≤ t} = ⋃ A ∈ T, {ω | F ω = A} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, T, Finset.mem_filter,
      Finset.mem_powerset]
    rw [slowestOrderStatistic_le_iff τ hk]
    constructor
    · intro h
      exact ⟨F ω, ⟨Finset.filter_subset _ _, h⟩, rfl⟩
    · rintro ⟨A, ⟨_, hA⟩, hFA⟩
      rw [← hFA] at hA
      exact hA
  have hdisj : (↑T : Set (Finset ℕ)).PairwiseDisjoint (fun A => {ω | F ω = A}) :=
    fun A _ B _ hAB => Set.disjoint_left.2 fun ω h1 h2 => hAB (h1.symm.trans h2)
  have hmeas : ∀ A ∈ T, MeasurableSet {ω | F ω = A} := by
    intro A hA
    rw [hFset A (hTsub A hA)]
    exact Finset.measurableSet_biInter _ fun i _ => hτ i (hU A i)
  rw [hset, measure_biUnion_finset hdisj hmeas,
    Finset.sum_congr rfl fun A hA => hFA A (hTsub A hA)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))
    (fun A hA => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hA).2))]
  have hinner : ∀ j ∈ Finset.range (k + 1),
      ∑ A ∈ T with A.card = j, s ^ A.card * (1 - s) ^ (N - A.card) =
        (N.choose j : ENNReal) * (1 - s) ^ (N - j) * s ^ j := by
    intro j hj
    have hTj : (T.filter fun A => A.card = j) = Finset.powersetCard j (Finset.range N) := by
      rw [Finset.powersetCard_eq_filter]
      ext A
      simp only [T, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, h3 ▸ Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)⟩, h3⟩
    have hconst : ∀ A ∈ T.filter (fun A => A.card = j),
        s ^ A.card * (1 - s) ^ (N - A.card) = s ^ j * (1 - s) ^ (N - j) := by
      intro A hA
      rw [(Finset.mem_filter.1 hA).2]
    rw [Finset.sum_congr rfl hconst, hTj, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_range, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hinner, ENNReal.toReal_sum (fun j _ => by finiteness)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_natCast]

end WantedExt.Biology.SlowestFirstPassageWanted
