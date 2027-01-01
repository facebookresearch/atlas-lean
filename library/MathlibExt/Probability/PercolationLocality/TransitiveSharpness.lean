/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.MeanField
public import MathlibExt.Probability.PercolationLocality.TwoPointGrowth

/-! # Sharpness of the bond threshold on countable locally finite transitive graphs -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ProductBondPercolation MeasureTheory
open scoped NNReal ENNReal

variable {V : Type*} [Countable V] (G : SimpleGraph V)

omit [Countable V] in
private theorem bounded_densities : BddBelow (insert 1 {p : ℝ | ∃ h₀ : 0 ≤ p, ∃ h₁ : p ≤ 1,
    0 < gbernoulliLaw p h₀ h₁ {ω | ∃ x : V, (gcluster G ω x).Infinite}}) := by
  refine ⟨0, fun q h => ?_⟩
  rcases Set.mem_insert_iff.mp h with rfl | ⟨h₀, _⟩
  · exact zero_le_one
  · exact h₀

/-- **Range of the bond critical probability.** On every countable graph, the threshold for
positive probability of an infinite cluster is in $[0,1]$.

Source: Local proof for the sharpness theorem for independent bonds; see [H. Duminil-Copin and V.
Tassion, *A new proof of the sharpness of the phase transition for Bernoulli percolation and the
Ising model* (Theorem 1.1 and §1.2)][DuminilCopinTassion2016Sharpness] for the surrounding
result. -/
theorem criticalProb_mem_unit : criticalProb G ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨le_csInf ⟨1, Set.mem_insert _ _⟩ (fun q h => ?_),
    csInf_le (bounded_densities G) (Set.mem_insert _ _)⟩
  rcases Set.mem_insert_iff.mp h with rfl | ⟨h₀, _⟩
  · exact zero_le_one
  · exact h₀

/-- **Positive survival bounds the critical probability.** If the root has positive probability
of an infinite cluster on a countable graph at density $p$, then $p_c\le p$.

Source: Local proof for the sharpness theorem for independent bonds; see [H. Duminil-Copin and V.
Tassion, *A new proof of the sharpness of the phase transition for Bernoulli percolation and the
Ising model* (Theorem 1.1 and §1.2)][DuminilCopinTassion2016Sharpness] for the surrounding
result. -/
theorem criticalProb_le_of_rootSurvival_pos (p : ℝ≥0) (hp : p ≤ 1) {o : V}
    (h : 0 < rootSurvival G p hp o) : criticalProb G ≤ p := by
  apply csInf_le (bounded_densities G)
  refine Set.mem_insert_of_mem _ ⟨p.2, hp, ?_⟩
  apply (ENNReal.toReal_pos_iff.mp h).1.trans_le
  exact measure_mono fun ω hω => ⟨o, hω⟩

/-- **Finite-size characterization of criticality.** For any root of a countable locally finite
vertex-transitive graph, the supremum of densities admitting a finite set $S$ of subunit flux
equals the critical probability for existence of an infinite cluster.

Source: Local proof for the sharpness theorem for independent bonds; see [H. Duminil-Copin and V.
Tassion, *A new proof of the sharpness of the phase transition for Bernoulli percolation and the
Ising model* (Theorem 1.1 and §1.2)][DuminilCopinTassion2016Sharpness] for the surrounding
result. -/
theorem fluxThreshold_eq_criticalProb [G.LocallyFinite] (ht : G.IsVertexTransitive) (o : V) :
    fluxThreshold G o = criticalProb G := by
  apply le_antisymm
  · apply csSup_le
    · refine ⟨0, le_rfl, zero_le_one, {o}, Finset.mem_singleton_self _, ?_⟩
      change boundaryFlux G 0 zero_le_one o {o} < 1
      simp [boundaryFlux]
    · rintro p ⟨h₀, h₁, S, ho, hφ⟩
      exact le_criticalProb_of_flux_lt_one G ht ⟨p, h₀⟩ h₁ S ho hφ
  · by_contra! h
    obtain ⟨q, ha, hb⟩ := exists_between h
    have hq := (fluxThreshold_pos G o).trans ha
    have h₁ := hb.trans_le (criticalProb_mem_unit G).2
    let p : ℝ≥0 := ⟨q, hq.le⟩
    have hmf := meanField_at_fluxThreshold G o p h₁ ha
    have hden := sub_pos.mpr (ha.trans h₁)
    exact hb.not_ge (criticalProb_le_of_rootSurvival_pos G p h₁.le
      ((div_pos (sub_pos.mpr ha) (mul_pos hq hden)).trans_le hmf))

/-- **Subcritical finite susceptibility.** At density $p<p_c$ on a countable, locally finite
vertex-transitive graph, the sum of connection probabilities from every root is finite.

Source: The subcritical susceptibility conclusion of [H. Duminil-Copin and V. Tassion, *A new
proof of the sharpness of the phase transition for Bernoulli percolation and the Ising model*
(Theorem 1.1 and §1.2)][DuminilCopinTassion2016Sharpness], proved here for the graph bond model.
-/
theorem summable_twoPoint_of_lt_criticalProb [G.LocallyFinite] (ht : G.IsVertexTransitive)
    (o : V) (p : ℝ≥0) (hp : p ≤ 1) (hlt : (p : ℝ) < criticalProb G) :
    Summable (twoPoint G p hp o) := by
  rw [← fluxThreshold_eq_criticalProb G ht o] at hlt
  obtain ⟨S, ho, hφ⟩ := exists_flux_lt_one_of_lt_threshold G o p hp hlt
  exact summable_twoPoint_of_flux_lt_one ht p hp S ho hφ

omit [Countable V] in
private theorem root_one [Infinite V] (hc : G.Connected) (o : V) :
    rootSurvival G 1 le_rfl o = 1 := by
  let allOpen : Sym2 V → Bool := fun _ => true
  have hg : openSubgraph G allOpen = G := by
    simp [openSubgraph, allOpen, SimpleGraph.fromEdgeSet_univ]
  have hcl : gcluster G allOpen o = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    change (openSubgraph G allOpen).Reachable o y
    rw [hg]
    exact hc o y
  have hf : (gcluster G allOpen o).Infinite := hcl ▸ Set.infinite_univ
  change ((Measure.infinitePi
    (fun _ : Sym2 V => ProbabilityTheory.bernoulliMeasure true false 1)).real _) = 1
  simp only [ProbabilityTheory.bernoulliMeasure_one, Measure.infinitePi_dirac, Measure.real]
  rw [Measure.dirac_apply_of_mem hf]; simp

/-- **Mean-field lower bound.** For independent bond percolation on an infinite countable
connected locally finite vertex-transitive graph and $p_c<p\le1$, the probability that the
root belongs to an infinite cluster is at least $(p-p_c)/(p(1-p_c))$.

Source: Nearest-neighbor form of [H. Duminil-Copin and V. Tassion, *A new proof of the sharpness
of the phase transition for Bernoulli percolation and the Ising model* (Theorem 1.1 and
§1.2)][DuminilCopinTassion2016Sharpness]; the parameter here is the bond density. -/
theorem meanField_rootSurvival [Infinite V] [G.LocallyFinite] (hc : G.Connected)
    (ht : G.IsVertexTransitive) (o : V) (p : ℝ≥0) (hp : p ≤ 1) (hlt : criticalProb G < p) :
    ((p : ℝ) - criticalProb G) / (p * (1 - criticalProb G)) ≤ rootSurvival G p hp o := by
  obtain he | h := eq_or_lt_of_le hp
  · subst p
    change criticalProb G < 1 at hlt
    rw [root_one G hc o, NNReal.coe_one, one_mul, div_self (sub_pos.mpr hlt).ne']
  · rw [← fluxThreshold_eq_criticalProb G ht o] at hlt ⊢
    exact meanField_at_fluxThreshold G o p h hlt

end MathlibExt.Probability.PercolationLocality
