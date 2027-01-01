/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy

/-!
# Partitions with null frontiers

For a finite Borel measure on a metric space, there are finite partitions of the space whose pieces
have null frontiers and are small on a given compact set
(`exists_partition_null_frontier_of_isCompact`). For a continuous map preserving the measure, the
pieces of the refinements of such a partition have null frontiers too
(`measure_frontier_iterateJoin`). For probability measures, the entropy of a finite partition is
continuous under weak convergence at a measure for which the pieces have null frontiers
(`tendsto_partitionEntropy`).
-/

@[expose] public section

namespace MathlibExt.Dynamics.Ergodic.VariationalPrinciple.Internal

open MeasureTheory Filter Topology Set
open scoped ENNReal
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy

private theorem frontier_iInter_fin_subset {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (A : Fin n → Set Y) :
    frontier (⋂ k, A k) ⊆ ⋃ k, frontier (A k) := by
  classical
  have h : (⋂ k, A k) = (⋃ k ∈ (Finset.univ : Finset (Fin n)), (A k)ᶜ)ᶜ := by
    ext z
    simp
  rw [h, frontier_compl]
  intro z hz
  obtain ⟨k, -, hk⟩ := Set.mem_iUnion₂.1 (Finset.frontier_biUnion_subset _ _ hz)
  rw [frontier_compl] at hk
  exact Set.mem_iUnion.2 ⟨k, hk⟩

/-- On a space with measurable open sets: if a continuous map preserves `μ` and the sets of a family
have `μ`-null frontiers, so do the pieces of the refinements of this family. -/
theorem measure_frontier_iterateJoin {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure Y} {T : Y → Y} (hTc : Continuous T)
    (hT : MeasurePreserving T μ μ) {ι : Type*} {ξ : ι → Set Y}
    (hξ : ∀ i, μ (frontier (ξ i)) = 0) (n : ℕ) (w : Fin n → ι) :
    μ (frontier (iterateJoin T ξ n w)) = 0 := by
  refine measure_mono_null (frontier_iInter_fin_subset _) (measure_iUnion_null fun k ↦ ?_)
  refine measure_mono_null ((hTc.iterate k).frontier_preimage_subset _) ?_
  rw [(hT.iterate k).measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet]
  exact hξ (w k)

/-- Let probability measures converge weakly to `μ`, on a space with measurable open sets whose
closed sets are approximated from outside by continuous functions (`HasOuterApproxClosed`), and let
`η` be a finite family of sets with `μ`-null frontiers. Then the entropies of `η` for these measures
converge to its entropy for `μ`. -/
theorem tendsto_partitionEntropy {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [HasOuterApproxClosed Y] {ι : Type*} {L : Filter ι}
    {μ : ProbabilityMeasure Y} {μs : ι → ProbabilityMeasure Y} (hlim : Tendsto μs L (𝓝 μ))
    {κ : Type*} [Fintype κ] {η : κ → Set Y} (hη : ∀ k, (μ : Measure Y) (frontier (η k)) = 0) :
    Tendsto (fun i ↦ partitionEntropy (μs i : Measure Y) η) L
      (𝓝 (partitionEntropy (μ : Measure Y) η)) := by
  unfold partitionEntropy
  refine tendsto_finsetSum _ fun k _ ↦ ?_
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim (hη k)
  have h' := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure Y) (η k))).comp h
  exact (Real.continuous_negMulLog.tendsto _).comp h'

open Metric

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

omit [MeasurableSpace Z] [BorelSpace Z] in
private theorem frontier_disjointed_subset {n : ℕ} (B : Fin n → Set Z) (k : Fin n) :
    frontier (disjointed B k) ⊆ ⋃ j, frontier (B j) := by
  classical
  rw [disjointed_eq_inter_compl]
  have hU : (⋂ j < k, (B j)ᶜ) = (⋃ j ∈ Finset.univ.filter (· < k), B j)ᶜ := by
    ext z
    simp
  rw [hU]
  refine (frontier_inter_subset _ _).trans ?_
  rintro z (⟨hz, -⟩ | ⟨-, hz⟩)
  · exact Set.mem_iUnion.2 ⟨k, hz⟩
  · rw [frontier_compl] at hz
    obtain ⟨j, -, hj⟩ := Set.mem_iUnion₂.1 (Finset.frontier_biUnion_subset _ _ hz)
    exact Set.mem_iUnion.2 ⟨j, hj⟩

/-- Let `μ` be a finite Borel measure on a metric space, `K₀` a compact set and `ε > 0`. The space
has a finite partition into measurable sets with `μ`-null frontiers in which any two points of `K₀`
in the same piece are at distance less than `ε`. -/
theorem exists_partition_null_frontier_of_isCompact (μ : Measure Z) [IsFiniteMeasure μ]
    {K₀ : Set Z} (hK₀ : IsCompact K₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (ξ : Fin r → Set Z), (∀ i, MeasurableSet (ξ i)) ∧
      Pairwise (Function.onFun Disjoint ξ) ∧ (⋃ i, ξ i) = Set.univ ∧
      (∀ i, ∀ z ∈ ξ i ∩ K₀, ∀ w ∈ ξ i ∩ K₀, dist z w < ε) ∧ ∀ i, μ (frontier (ξ i)) = 0 := by
  classical
  have hball : ∀ x : Z, ∃ r ∈ Set.Ioo (ε / 4) (ε / 2), μ (frontier (ball x r)) = 0 := fun x ↦ by
    simpa only [thickening_singleton] using
      exists_null_frontier_thickening μ {x} (show ε / 4 < ε / 2 by linarith)
  choose ρ hρ hρ0 using hball
  obtain ⟨t, ht⟩ := hK₀.elim_finite_subcover (fun x : K₀ ↦ ball (x : Z) (ρ x))
    (fun x ↦ isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (by linarith [(hρ x).1])⟩)
  set n := t.card with hn
  set e := t.equivFin with he
  set c : Fin n → Z := fun k ↦ ((e.symm k : K₀) : Z) with hc
  set B : Fin (n + 1) → Set Z := fun k ↦
    if h : (k : ℕ) < n then ball (c ⟨k, h⟩) (ρ (c ⟨k, h⟩)) else Set.univ with hB
  have hBm : ∀ k, MeasurableSet (B k) := fun k ↦ by
    simp only [hB]
    split_ifs
    · exact isOpen_ball.measurableSet
    · exact MeasurableSet.univ
  refine ⟨n + 1, disjointed B, fun k ↦ ?_, disjoint_disjointed B, ?_, fun k z hz w hw ↦ ?_,
    fun k ↦ ?_⟩
  · rw [disjointed_eq_inter_compl]
    exact (hBm k).inter (MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ (hBm j).compl)
  · rw [iUnion_disjointed]
    refine Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.2 ⟨Fin.last n, ?_⟩
    simp [hB]
  · by_cases hk : (k : ℕ) < n
    · have hz' := disjointed_subset B k hz.1
      have hw' := disjointed_subset B k hw.1
      simp only [hB, hk, ↓reduceDIte, mem_ball] at hz' hw'
      calc dist z w ≤ dist z (c ⟨k, hk⟩) + dist (c ⟨k, hk⟩) w := dist_triangle _ _ _
        _ < ρ (c ⟨k, hk⟩) + ρ (c ⟨k, hk⟩) := by
          rw [dist_comm (c ⟨k, hk⟩) w]
          exact add_lt_add hz' hw'
        _ < ε := by linarith [(hρ (c ⟨k, hk⟩)).2]
    · exfalso
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (ht hz.2)
      have hzdis := hz.1
      rw [disjointed_eq_inter_compl] at hzdis
      have hj : ((Fin.castSucc (e ⟨x, hx⟩) : Fin (n + 1)) : ℕ) < n := by
        rw [Fin.val_castSucc]
        exact (e ⟨x, hx⟩).isLt
      have hlt : (Fin.castSucc (e ⟨x, hx⟩) : Fin (n + 1)) < k := by
        rw [Fin.lt_def]
        omega
      have hnot := Set.mem_iInter₂.1 hzdis.2 _ hlt
      apply hnot
      simp only [hB, hj, ↓reduceDIte]
      have hcx : c ⟨((Fin.castSucc (e ⟨x, hx⟩) : Fin (n + 1)) : ℕ), hj⟩ = (x : Z) := by
        simp [hc, Fin.val_castSucc]
      rw [hcx]
      exact hzx
  · refine measure_mono_null (frontier_disjointed_subset B k) (measure_iUnion_null fun j ↦ ?_)
    simp only [hB]
    split_ifs with hj
    · exact hρ0 _
    · simp

end MathlibExt.Dynamics.Ergodic.VariationalPrinciple.Internal
