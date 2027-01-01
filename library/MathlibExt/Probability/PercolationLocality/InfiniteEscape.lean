/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.EscapeDifferential
public import MathlibExt.Probability.PercolationLocality.FluxThreshold

/-! # Escape probabilities decrease to the infinite-cluster probability -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph ProductBondPercolation StatMech MeasureTheory Filter Topology
open scoped NNReal

variable {V : Type*} (G : SimpleGraph V)

/-- **Infinite-cluster probability.** The real-valued Bernoulli bond probability that the open
cluster of the specified vertex $o$ is infinite.

Source: Local definition for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
noncomputable def rootSurvival (p : ℝ≥0) (hp : p ≤ 1) (o : V) : ℝ :=
  (gbernoulliLaw (V := V) (p : ℝ) p.2 hp).real {ω | (gcluster G ω o).Infinite}

private theorem open_edge_info {e : Sym2 V} {ω : Sym2 V → Bool}
    (he : e ∈ (openSubgraph G ω).edgeSet) : e ∈ G.edgeSet ∧ ω e = true := by
  simp only [openSubgraph, edgeSet_inf, edgeSet_fromEdgeSet, Set.mem_inter_iff,
    Set.mem_sdiff, Set.mem_ofPred_eq] at he
  exact ⟨he.2, he.1.1⟩

/-- **Finite determination of escape.** For a locally finite graph, escape from $L$ in the
open graph is equivalent to escape within its finite escape window.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem escapeWindow_exact [G.LocallyFinite] (L : Finset V) (o : V) :
    windowEscape G (escapeWindow G L) L o = {ω | Escapes (openSubgraph G ω) L o} := by
  classical
  ext ω
  constructor
  · rintro ⟨y, hy, hw⟩; exact ⟨y, hy, hw.mono inf_le_left⟩
  · rintro ⟨t, ht, ⟨w⟩⟩
    by_cases ho : o ∈ L
    · obtain ⟨x, y, pre, hxy, _, hx, hy, hpre, _⟩ := split_first_exit w (L : Set V) ho ht
      have pre' : (windowGraph G (escapeWindow G L) ω).Reachable o x := by
        refine ⟨pre.transfer _ (fun e he => mem_window_edges.mpr ?_)⟩
        have hinfo := open_edge_info G (pre.edges_subset_edgeSet he)
        exact ⟨hinfo.1, hinfo.2, Finset.mem_union_left _ (Finset.mem_sym2_iff.mpr
          (fun z hz => hpre z (Walk.mem_support_of_mem_edges he hz)))⟩
      have hi := open_edge_info G (show s(x,y) ∈ (openSubgraph G ω).edgeSet from hxy)
      have hadj : (windowGraph G (escapeWindow G L) ω).Adj x y := mem_window_edges.mpr
        ⟨hi.1, hi.2, boundary_mem_escapeWindow G (le_refl L) (mem_boundaryPairs.mpr ⟨hx, hi.1, hy⟩)⟩
      exact ⟨y, hy, pre'.trans hadj.reachable⟩
    · exact ⟨o, ho, .refl o⟩

/-- **Exhausting the cluster event.** A cluster is infinite exactly when it escapes every finite
set of vertices. For a locally finite graph $G$ each test only needs its finite escape window.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem iInter_escapeWindow [G.LocallyFinite] (o : V) :
    (⋂ L : Finset V, windowEscape G (escapeWindow G L) L o) = {ω | (gcluster G ω o).Infinite} := by
  classical
  simp_rw [escapeWindow_exact]
  ext ω
  rw [Set.mem_iInter]
  constructor
  · intro h hf
    obtain ⟨y, hy, hw⟩ := h hf.toFinset
    exact hy (hf.mem_toFinset.mpr hw)
  · intro hinf L
    by_contra h
    apply hinf
    apply L.finite_toSet.subset
    intro y hy
    exact of_not_not (fun hn => h ⟨y, hn, hy⟩)

/-- **Limit of the escape polynomial.** On a countable locally finite graph, as finite vertex set
$S$s exhaust the graph under inclusion, their escape probabilities converge to the probability
that the root is in an infinite cluster.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem tendsto_escapePoly [Countable V] [G.LocallyFinite] (p : ℝ≥0) (hp : p ≤ 1) (o : V) :
    Tendsto (fun L => escapePoly G L o p) atTop (𝓝 (rootSurvival G p hp o)) := by
  classical
  let A (L : Finset V) := windowEscape G (escapeWindow G L) L o
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  have hm (L : Finset V) : MeasurableSet (A L) := StatMech.Percolation.measurableSet_of_dependsOn
    (ih_indicator_dependsOn_of_event (windowEscape_dependsOn G _ _ _))
  have hanti : Antitone A := by
    intro L K h
    dsimp [A]; rw [escapeWindow_exact, escapeWindow_exact]
    rintro ω ⟨y, hy, hw⟩; exact ⟨y, fun hyL => hy (h hyL), hw⟩
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun L => (hm L).nullMeasurableSet) hanti
    ⟨∅, measure_ne_top μ _⟩
  have hset : (⋂ L, A L) = {ω | (gcluster G ω o).Infinite} := iInter_escapeWindow G o
  rw [hset] at ht
  simp_rw [escapePoly_eq G _ o p hp]
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht

end MathlibExt.Probability.PercolationLocality
