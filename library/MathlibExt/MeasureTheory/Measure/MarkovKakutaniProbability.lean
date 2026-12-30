/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.MeasureTheory.Measure.MarkovKakutaniProbability.Internal.Averages

/-!
# Fixed points of maps on compact convex sets of probability measures

Let `Y` be a topological space with its Borel σ-algebra in which closed sets are approximated from
outside by continuous functions (`HasOuterApproxClosed`), such as a metrizable space, and give the
probability measures on `Y` the topology of weak convergence. If the pushforwards by commuting
continuous maps `Y → Y` map a nonempty compact convex set of probability measures into itself, these
pushforwards have a common fixed measure in it (`exists_common_fixed`).

The Markov–Kakutani theorem for compact convex subsets of a normed space is
`markovKakutani_commonFixedPoint` in `MathlibExt.Analysis.FunctionalAnalysis.MarkovKakutani`; it
does not apply directly here, where compactness is for the weak convergence of measures.
-/

@[expose] public section

namespace MathlibExt.MarkovKakutaniProbability

open MeasureTheory Filter Topology Set
open scoped ENNReal
open MathlibExt.MarkovKakutaniProbability.Internal

section MarkovKakutani

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [HasOuterApproxClosed Y]

omit [TopologicalSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y] in
private theorem pushAvg_zero (T : Y → Y) (ν : Measure Y) : pushAvg T ν 0 = ν := by
  simp [pushAvg]

omit [TopologicalSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y] in
private theorem pushAvg_succ (T : Y → Y) (ν : Measure Y) (n : ℕ) :
    pushAvg T ν (n + 1) =
      (((n + 1 : ℕ) : ℝ≥0∞) * ((n + 1 + 1 : ℕ) : ℝ≥0∞)⁻¹) • pushAvg T ν n +
        ((n + 1 + 1 : ℕ) : ℝ≥0∞)⁻¹ • ν.map T^[n + 1] := by
  have h1 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have h2 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hc : ((n + 1 : ℕ) : ℝ≥0∞) * ((n + 1 + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ =
      ((n + 1 + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [mul_comm (((n + 1 : ℕ) : ℝ≥0∞)), mul_assoc, ENNReal.mul_inv_cancel h1 h2, mul_one]
  unfold pushAvg
  rw [Finset.sum_range_succ (fun k ↦ ν.map T^[k]) (n + 1), smul_add, smul_smul, hc]

omit [TopologicalSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y] in
private theorem map_iterate_mem {S : Set (Measure Y)} {T : Y → Y} (hT : Measurable T)
    (hmaps : ∀ ν ∈ S, ν.map T ∈ S) {ν : Measure Y} (hν : ν ∈ S) (k : ℕ) :
    ν.map T^[k] ∈ S := by
  induction k with
  | zero => simpa using hν
  | succ k ih =>
    rw [Function.iterate_succ', ← Measure.map_map hT (hT.iterate k)]
    exact hmaps _ ih

omit [TopologicalSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y] in
private theorem pushAvg_mem {S : Set (Measure Y)}
    (hconv : ∀ ν₁ ∈ S, ∀ ν₂ ∈ S, ∀ a b : ℝ≥0∞, a + b = 1 → a • ν₁ + b • ν₂ ∈ S)
    {T : Y → Y} (hT : Measurable T) (hmaps : ∀ ν ∈ S, ν.map T ∈ S) {ν : Measure Y}
    (hν : ν ∈ S) (n : ℕ) : pushAvg T ν n ∈ S := by
  induction n with
  | zero => rw [pushAvg_zero]; exact hν
  | succ n ih =>
    rw [pushAvg_succ]
    refine hconv _ ih _ (map_iterate_mem hT hmaps hν (n + 1)) _ _ ?_
    have h1 : ((n + 1 + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    have h2 : ((n + 1 + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [← add_one_mul, show ((n + 1 : ℕ) : ℝ≥0∞) + 1 = ((n + 1 + 1 : ℕ) : ℝ≥0∞) by push_cast; ring,
      ENNReal.mul_inv_cancel h1 h2]

/-- On a space with `HasOuterApproxClosed`, a continuous map whose pushforward sends into itself a
nonempty convex set of probability measures, compact for the topology of weak convergence, fixes a
measure of this set (the averaging argument). -/
private theorem exists_map_eq_of_isCompact_convex {S : Set (Measure Y)}
    (hprob : ∀ ν ∈ S, IsProbabilityMeasure ν)
    (hcomp : IsCompact {ν : ProbabilityMeasure Y | (ν : Measure Y) ∈ S}) (hne : S.Nonempty)
    (hconv : ∀ ν₁ ∈ S, ∀ ν₂ ∈ S, ∀ a b : ℝ≥0∞, a + b = 1 → a • ν₁ + b • ν₂ ∈ S)
    {T : Y → Y} (hT : Continuous T) (hmaps : ∀ ν ∈ S, ν.map T ∈ S) :
    ∃ μ ∈ S, μ.map T = μ := by
  obtain ⟨ν₀, hν₀⟩ := hne
  have hν₀p := hprob ν₀ hν₀
  have hmem := pushAvg_mem hconv hT.measurable hmaps hν₀
  set P : ℕ → ProbabilityMeasure Y := fun n ↦ ⟨pushAvg T ν₀ n, hprob _ (hmem n)⟩ with hPdef
  obtain ⟨μ, hμK, hμ⟩ := hcomp (f := Filter.map P atTop)
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun n ↦ hmem n)))
  exact ⟨μ, hμK, map_eq_of_clusterPt_pushAvg hT (fun _ ↦ ν₀) P (fun n ↦ rfl) hμ⟩

/-- Let `Y` be a topological space with its Borel σ-algebra in which closed sets are approximated
from outside by continuous functions (`HasOuterApproxClosed`). If the pushforwards by a commuting
family of continuous self-maps of `Y` preserve a nonempty weakly compact convex set of probability
measures, those pushforwards have a common fixed measure in the set (Markov–Kakutani). -/
theorem exists_common_fixed {ι : Type*} (Φ : ι → Y → Y)
    (hΦ : ∀ i, Continuous (Φ i)) (hcomm : ∀ i j, Φ i ∘ Φ j = Φ j ∘ Φ i) {S : Set (Measure Y)}
    (hprob : ∀ ν ∈ S, IsProbabilityMeasure ν)
    (hcomp : IsCompact {ν : ProbabilityMeasure Y | (ν : Measure Y) ∈ S}) (hne : S.Nonempty)
    (hconv : ∀ ν₁ ∈ S, ∀ ν₂ ∈ S, ∀ a b : ℝ≥0∞, a + b = 1 → a • ν₁ + b • ν₂ ∈ S)
    (hmaps : ∀ i, ∀ ν ∈ S, ν.map (Φ i) ∈ S) :
    ∃ μ ∈ S, ∀ i, μ.map (Φ i) = μ := by
  classical
  set K : Set (ProbabilityMeasure Y) := {ν | (ν : Measure Y) ∈ S} with hK
  set Fx : ι → Set (ProbabilityMeasure Y) := fun i ↦ {ν | ν.map (Φ i) = ν} with hFxdef
  have hFx : ∀ i, IsClosed (Fx i) := fun i ↦
    isClosed_eq (ProbabilityMeasure.continuous_map (hΦ i)) continuous_id
  have hmemFx : ∀ i (ν : ProbabilityMeasure Y), ν ∈ Fx i ↔ (ν : Measure Y).map (Φ i) = ν :=
    fun i ν ↦ ⟨fun h ↦ congrArg ProbabilityMeasure.toMeasure h,
      fun h ↦ ProbabilityMeasure.toMeasure_injective h⟩
  have hfin : ∀ u : Finset ι, (K ∩ ⋂ i ∈ u, Fx i).Nonempty := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      obtain ⟨ν, hν⟩ := hne
      refine ⟨⟨ν, hprob ν hν⟩, hν, Set.mem_iInter₂.2 fun i hi ↦ ?_⟩
      exact absurd hi (Finset.notMem_empty i)
    | @insert j u hj ih =>
      set S' : Set (Measure Y) := {ν | ν ∈ S ∧ ∀ i ∈ u, ν.map (Φ i) = ν} with hS'
      have hS'comp : IsCompact {ν : ProbabilityMeasure Y | (ν : Measure Y) ∈ S'} := by
        have hset : {ν : ProbabilityMeasure Y | (ν : Measure Y) ∈ S'} = K ∩ ⋂ i ∈ u, Fx i := by
          ext ν
          simp only [hS', hK, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, hmemFx]
        rw [hset]
        exact hcomp.inter_right (isClosed_biInter fun i _ ↦ hFx i)
      have hS'ne : S'.Nonempty := by
        obtain ⟨ν, hνK, hνF⟩ := ih
        refine ⟨ν, hνK, fun i hi ↦ ?_⟩
        exact (hmemFx i ν).1 (Set.mem_iInter₂.1 hνF i hi)
      have hS'conv : ∀ ν₁ ∈ S', ∀ ν₂ ∈ S', ∀ a b : ℝ≥0∞, a + b = 1 → a • ν₁ + b • ν₂ ∈ S' := by
        intro ν₁ h₁ ν₂ h₂ a b hab
        refine ⟨hconv ν₁ h₁.1 ν₂ h₂.1 a b hab, fun i hi ↦ ?_⟩
        rw [Measure.map_add _ _ (hΦ i).measurable, Measure.map_smul, Measure.map_smul, h₁.2 i hi,
          h₂.2 i hi]
        all_goals exact (hΦ i).measurable.aemeasurable
      have hS'maps : ∀ ν ∈ S', ν.map (Φ j) ∈ S' := by
        intro ν hν
        refine ⟨hmaps j ν hν.1, fun i hi ↦ ?_⟩
        rw [Measure.map_map (hΦ i).measurable (hΦ j).measurable, hcomm i j,
          ← Measure.map_map (hΦ j).measurable (hΦ i).measurable, hν.2 i hi]
      have hS'prob : ∀ ν ∈ S', IsProbabilityMeasure ν := fun ν h ↦ hprob ν h.1
      obtain ⟨μ, hμS', hμj⟩ := exists_map_eq_of_isCompact_convex hS'prob
        hS'comp hS'ne hS'conv (hΦ j) hS'maps
      refine ⟨⟨μ, hprob μ hμS'.1⟩, hμS'.1, ?_⟩
      refine Set.mem_iInter₂.2 fun i hi ↦ (hmemFx i _).2 ?_
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · exact hμj
      · exact hμS'.2 i hi'
  obtain ⟨μ, hμK, hμF⟩ := hcomp.inter_iInter_nonempty Fx hFx hfin
  exact ⟨μ, hμK, fun i ↦ (hmemFx i μ).1 (Set.mem_iInter.1 hμF i)⟩

end MarkovKakutani

end MathlibExt.MarkovKakutaniProbability
