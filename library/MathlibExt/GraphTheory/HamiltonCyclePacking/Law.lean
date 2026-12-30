/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Elementary probabilities in the binomial random graph
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open SimpleGraph MeasureTheory Measure unitInterval ProbabilityTheory

/-- Every set of simple graphs on `Fin n` is measurable. -/
instance {n : ℕ} : DiscreteMeasurableSpace (SimpleGraph (Fin n)) := by
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨fun G => by
    have h : edgeSet ⁻¹' {G.edgeSet} = {G} := by
      ext H
      simp [edgeSet_injective.eq_iff]
    rw [← h]
    exact measurable_edgeSet (measurableSet_singleton G.edgeSet)⟩
  exact inferInstance

/-- In the binomial random graph, requiring every pair in `A` and forbidding every pair in `B` has
probability `p ^ #A * (1 - p) ^ #B` for disjoint sets of non-diagonal pairs. -/
theorem prob_cylinder {n : ℕ} (p : I) (A B : Finset (Sym2 (Fin n)))
    (hA : ∀ e ∈ A, ¬ e.IsDiag) (hB : ∀ e ∈ B, ¬ e.IsDiag) (hAB : Disjoint A B) :
    (binomialRandom (Fin n) p).real
      {G | (∀ e ∈ A, e ∈ G.edgeSet) ∧ ∀ e ∈ B, e ∉ G.edgeSet} =
      (p : ℝ) ^ A.card * (1 - p : ℝ) ^ B.card := by
  classical
  rw [measureReal_def, SimpleGraph.binomialRandom_eq_map, Measure.map_apply
    SimpleGraph.measurable_fromEdgeSet (Set.toFinite _).measurableSet]
  have heq : fromEdgeSet ⁻¹' {G : SimpleGraph (Fin n) |
      (∀ e ∈ A, e ∈ G.edgeSet) ∧ ∀ e ∈ B, e ∉ G.edgeSet} =
      {t | (∀ e ∈ A, e ∈ t) ∧ ∀ e ∈ B, e ∉ t} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, edgeSet_fromEdgeSet, Set.mem_sdiff,
      Sym2.mem_diagSet]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun e he => (h1 e he).1, fun e he h => h2 e he ⟨h, hB e he⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun e he => ⟨h1 e he, hA e he⟩, fun e he h => h2 e he h.1⟩
  rw [heq, ProbabilityTheory.setBernoulli_apply']
  have hc : (fun p : Sym2 (Fin n) → Prop => {i | p i}) ⁻¹'
      {t | (∀ e ∈ A, e ∈ t) ∧ ∀ e ∈ B, e ∉ t} =
      cylinder (A ∪ B) ({fun e : (A ∪ B : Finset (Sym2 (Fin n))) => (e : Sym2 (Fin n)) ∈ A} :
        Set ((A ∪ B : Finset (Sym2 (Fin n))) → Prop)) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, cylinder, Set.mem_singleton_iff, funext_iff,
      Subtype.forall, Finset.restrict_def, Finset.mem_union, eq_iff_iff]
    constructor
    · rintro ⟨h1, h2⟩ e he
      rcases he with he | he
      · exact iff_of_true (h1 e he) he
      · exact iff_of_false (h2 e he) (Finset.disjoint_right.mp hAB he)
    · intro h
      exact ⟨fun e he => (h e (.inl he)).mpr he,
        fun e he hf => Finset.disjoint_right.mp hAB he ((h e (.inr he)).mp hf)⟩
  rw [hc, Measure.infinitePi_cylinder _ (measurableSet_singleton _), Measure.pi_singleton,
    ENNReal.toReal_prod, Finset.prod_coe_sort (A ∪ B) (fun e =>
      (bernoulliMeasure (e ∈ Sym2.diagSetᶜ) False p {e ∈ A}).toReal), Finset.prod_union hAB]
  congr 1
  · rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun e he => ?_
    have := hA e he
    simp [bernoulliMeasure_def, he, this]
  · rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun e he => ?_
    have := hB e he
    have h2 := Finset.disjoint_right.mp hAB he
    simp [bernoulliMeasure_def, h2, this]

/-- For a finite family of events on a finite discrete probability space, the probability of no
occurrences times the square of the expected count is at most the variance of the count. -/
theorem second_moment {Ω ι : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Finite Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype ι] (E : ι → Set Ω) :
    μ.real {ω | ∀ i, ω ∉ E i} * (∑ i, μ.real (E i)) ^ 2 ≤
      ∑ i, ∑ j, μ.real (E i ∩ E j) - (∑ i, μ.real (E i)) ^ 2 := by
  classical
  set m := ∑ i, μ.real (E i) with hm
  let X (ω : Ω) : ℝ := ∑ i, (E i).indicator 1 ω
  have hint (f : Ω → ℝ) : Integrable f μ := Integrable.of_finite
  have hX : ∫ ω, X ω ∂μ = m := by
    simp only [X]
    rw [integral_finsetSum _ fun i _ => hint _]
    exact Finset.sum_congr rfl fun i _ => integral_indicator_one (.of_discrete)
  have hX2 : ∫ ω, X ω ^ 2 ∂μ = ∑ i, ∑ j, μ.real (E i ∩ E j) := by
    have h (ω : Ω) : X ω ^ 2 = ∑ i, ∑ j, (E i ∩ E j).indicator (1 : Ω → ℝ) ω := by
      simp only [X, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : ω ∈ E i <;> by_cases h2 : ω ∈ E j <;> simp [h1, h2]
    simp only [h]
    rw [integral_finsetSum _ fun i _ => hint _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint _]
    exact Finset.sum_congr rfl fun j _ => integral_indicator_one (.of_discrete)
  have hvar : ∫ ω, (X ω - m) ^ 2 ∂μ = ∑ i, ∑ j, μ.real (E i ∩ E j) - m ^ 2 := by
    have h (ω : Ω) : (X ω - m) ^ 2 = X ω ^ 2 - 2 * m * X ω + m ^ 2 := by ring
    simp only [h]
    rw [integral_add (hint _) (hint _), integral_sub (hint _) (hint _), integral_const_mul, hX,
      hX2]
    simp
    ring
  rw [← hvar]
  have hle : ∫ ω, m ^ 2 * {ω | ∀ i, ω ∉ E i}.indicator 1 ω ∂μ ≤ ∫ ω, (X ω - m) ^ 2 ∂μ := by
    refine integral_mono (hint _) (hint _) fun ω => ?_
    by_cases h : ω ∈ {ω | ∀ i, ω ∉ E i}
    · have h' : ∀ i, ω ∉ E i := h
      simp [X, h', h]
    · simp only [Set.indicator_of_notMem h, mul_zero]
      positivity
  rw [integral_const_mul, integral_indicator_one (.of_discrete)] at hle
  linarith

open Classical in
/-- For a finite family of events on a finite discrete probability space, the probability of at
most half the expected count times the squared mean is at most four times the variance. -/
theorem second_moment_half {Ω ι : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [Finite Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype ι] (E : ι → Set Ω) :
    μ.real {ω | ((Finset.univ.filter fun i => ω ∈ E i).card : ℝ) ≤ (∑ i, μ.real (E i)) / 2} *
      (∑ i, μ.real (E i)) ^ 2 ≤
      4 * (∑ i, ∑ j, μ.real (E i ∩ E j) - (∑ i, μ.real (E i)) ^ 2) := by
  set m := ∑ i, μ.real (E i) with hm
  let X (ω : Ω) : ℝ := ∑ i, (E i).indicator 1 ω
  have hXc (ω : Ω) : X ω = ((Finset.univ.filter fun i => ω ∈ E i).card : ℝ) := by
    simp only [X, Set.indicator_apply, Pi.one_apply]
    rw [Finset.sum_boole]
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hint (f : Ω → ℝ) : Integrable f μ := Integrable.of_finite
  have hX : ∫ ω, X ω ∂μ = m := by
    simp only [X]
    rw [integral_finsetSum _ fun i _ => hint _]
    exact Finset.sum_congr rfl fun i _ => integral_indicator_one (.of_discrete)
  have hX2 : ∫ ω, X ω ^ 2 ∂μ = ∑ i, ∑ j, μ.real (E i ∩ E j) := by
    have h (ω : Ω) : X ω ^ 2 = ∑ i, ∑ j, (E i ∩ E j).indicator (1 : Ω → ℝ) ω := by
      simp only [X, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : ω ∈ E i <;> by_cases h2 : ω ∈ E j <;> simp [h1, h2]
    simp only [h]
    rw [integral_finsetSum _ fun i _ => hint _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint _]
    exact Finset.sum_congr rfl fun j _ => integral_indicator_one (.of_discrete)
  have hvar : ∫ ω, (X ω - m) ^ 2 ∂μ = ∑ i, ∑ j, μ.real (E i ∩ E j) - m ^ 2 := by
    have h (ω : Ω) : (X ω - m) ^ 2 = X ω ^ 2 - 2 * m * X ω + m ^ 2 := by ring
    simp only [h]
    rw [integral_add (hint _) (hint _), integral_sub (hint _) (hint _), integral_const_mul, hX,
      hX2]
    simp
    ring
  rw [← hvar]
  set B : Set Ω := {ω | ((Finset.univ.filter fun i => ω ∈ E i).card : ℝ) ≤ m / 2}
  have hle : ∫ ω, m ^ 2 / 4 * B.indicator 1 ω ∂μ ≤ ∫ ω, (X ω - m) ^ 2 ∂μ := by
    refine integral_mono (hint _) (hint _) fun ω => ?_
    by_cases h : ω ∈ B
    · have h' : X ω ≤ m / 2 := by rw [hXc]; exact h
      simp only [Set.indicator_of_mem h, Pi.one_apply, mul_one]
      nlinarith
    · simp only [Set.indicator_of_notMem h, mul_zero]
      positivity
  rw [integral_const_mul, integral_indicator_one (.of_discrete)] at hle
  linarith

/-- The pairs at a vertex. -/
def starPairs {n : ℕ} (v : Fin n) : Finset (Sym2 (Fin n)) :=
  (Finset.univ.erase v).image fun u => s(v, u)

/-- A pair belongs to the star at `v` exactly when it contains `v` and is not diagonal. -/
theorem mem_starPairs {n : ℕ} {v : Fin n} {e : Sym2 (Fin n)} :
    e ∈ starPairs v ↔ v ∈ e ∧ ¬ e.IsDiag := by
  classical
  induction e with | _ a b
  simp only [starPairs, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
    Sym2.mem_iff, Sym2.mk_isDiag_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨.inl rfl, fun h => hu h.symm⟩
    · exact ⟨.inr rfl, hu⟩
  · rintro ⟨rfl | rfl, h⟩
    · exact ⟨b, fun h' => h h'.symm, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨a, h, .inr ⟨rfl, rfl⟩⟩

/-- The star at a vertex of `Fin n` has `n - 1` pairs. -/
theorem card_starPairs {n : ℕ} (v : Fin n) : (starPairs v).card = n - 1 := by
  classical
  rw [starPairs, Finset.card_image_of_injective _ (fun a b h => Sym2.congr_right.mp h),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- The stars at two distinct vertices of `Fin n` have `2n - 3` pairs in their union. -/
theorem card_starPairs_union {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    (starPairs u ∪ starPairs v).card = 2 * n - 3 := by
  classical
  have hi : starPairs u ∩ starPairs v = {s(u, v)} := by
    ext e
    simp only [Finset.mem_inter, mem_starPairs, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h3⟩, h2, -⟩
      exact ((Sym2.mem_and_mem_iff h).mp ⟨h1, h2⟩)
    · rintro rfl
      simp [h]
  have := Finset.card_union_add_card_inter (starPairs u) (starPairs v)
  rw [hi, card_starPairs, card_starPairs, Finset.card_singleton] at this
  have hn : 1 < n := by
    have := u.isLt; have := v.isLt
    rcases Nat.lt_or_ge 1 n with h' | h'
    · exact h'
    · exact absurd (Fin.ext (by omega)) h
  omega

/-- For a set `S` of non-diagonal pairs, the probability that at least `k` of them are missing is
at most `(#S choose k) (1 - p) ^ k`. -/
theorem prob_missing_ge {n : ℕ} (p : I) (S : Finset (Sym2 (Fin n))) (hS : ∀ e ∈ S, ¬ e.IsDiag)
    (k : ℕ) : (binomialRandom (Fin n) p).real
      {G | ∃ T ⊆ S, T.card = k ∧ ∀ e ∈ T, e ∉ G.edgeSet} ≤ S.card.choose k * (1 - p : ℝ) ^ k := by
  classical
  have hset : {G : SimpleGraph (Fin n) | ∃ T ⊆ S, T.card = k ∧ ∀ e ∈ T, e ∉ G.edgeSet} =
      ⋃ T ∈ S.powersetCard k, {G | ∀ e ∈ T, e ∉ G.edgeSet} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard, exists_prop, and_assoc]
  rw [hset]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have h1 : ∀ T ∈ S.powersetCard k, (binomialRandom (Fin n) p).real
      {G | ∀ e ∈ T, e ∉ G.edgeSet} = (1 - p : ℝ) ^ k := by
    intro T hT
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.mp hT
    have := prob_cylinder p ∅ T (by simp) (fun e he => hS e (h1 he)) (by simp)
    simpa [h2] using this
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

end MathlibExt.GraphTheory.HamiltonCyclePacking
