/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph

/-!
# Chromatic index of a loopless multigraph

The chromatic index of a loopless multigraph with finitely many edges, as the chromatic number of
its line graph, and its specification: the least number of colours of a proper edge colouring,
which `Nat.card E` colours always achieve and which is zero exactly when there are no edges.

## References

* J. McDonald, "On Galvin orientations of line graphs and list-edge-colouring", arXiv:1508.01820v1
  (2015), Section 1.
* Reinhard Diestel, *Graph Theory*, 6th ed., [Chapter 5, p. 124](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=2),
  for colourings of a simple graph’s edges and its line graph.
* G. Chen, G. Jing and W. Zang, "Proof of the Goldberg–Seymour conjecture on edge–colorings of
  multigraphs", Journal of Combinatorial Optimization 50(3), article 23 (2025), Sections 1 and 2.1.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.ChromaticIndexWanted

/-- The chromatic index of a loopless multigraph with finitely many edge identities is the
natural-valued chromatic number of its line graph. -/
public noncomputable def chromaticIndex {V E : Type*} [Finite E]
    (M : SimpleGraph.EdgeIndexedMultigraph V E) : ℕ :=
  M.lineGraph.chromaticNumber.toNat

/-- **Chromatic index of a loopless multigraph.** Let `M` be a loopless multigraph with finitely
many edges. A proper edge colouring with `k` colours is a map from edge identities to `Fin k`
giving distinct colours to distinct edges sharing an endpoint, including parallel edges. The
chromatic index is the least natural number admitting such a colouring.
Since the edges are finite, a colouring exists with `Nat.card E` colours, and the chromatic
index is zero exactly when the edge type is empty.

Sources:
- G. Chen, G. Jing and W. Zang, *Proof of the Goldberg–Seymour conjecture on edge–colorings
  of multigraphs*, Journal of Combinatorial Optimization 50(3), article 23 (2025),
  doi:10.1007/s10878-025-01348-6, Sections 1 and 2.1. The [introduction, p. 2](https://arxiv.org/pdf/1901.10316v2#page=2)
  defines the chromatic index of a multigraph as the minimum number of colours in a proper
  edge colouring.
- Reinhard Diestel, *Graph Theory*, 6th ed.,
  [Chapter 5, p. 124](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=2),
  identifies edge colouring with vertex colouring of the line graph for simple graphs.
  The finite-edge bound and the empty-edge characterization are proved here.
- J. McDonald, "On Galvin orientations of line graphs and list-edge-colouring",
  arXiv:1508.01820v1 (2015), Section 1, p. 1. -/
public theorem chromaticIndex_spec {V E : Type*} [Finite E]
    (M : SimpleGraph.EdgeIndexedMultigraph V E) :
    (∀ k : ℕ, chromaticIndex M ≤ k ↔
      ∃ c : E → Fin k, ∀ e f : E, e ≠ f →
        (∃ v : V, M.Inc v e ∧ M.Inc v f) → c e ≠ c f) ∧
    M.lineGraph.Colorable (Nat.card E) ∧
    (chromaticIndex M = 0 ↔ IsEmpty E) := by
  classical
  have : Fintype E := Fintype.ofFinite E
  obtain ⟨m, hm⟩ : ∃ m : ℕ, M.lineGraph.chromaticNumber = m :=
    ⟨_, (ENat.natCast_toNat (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr
      ⟨_, SimpleGraph.colorable_of_fintype M.lineGraph⟩)).symm⟩
  have hidx : chromaticIndex M = m := by simp [chromaticIndex, hm]
  have hcol : ∀ k : ℕ, M.lineGraph.Colorable k ↔
      ∃ c : E → Fin k, ∀ e f : E, e ≠ f → (∃ v : V, M.Inc v e ∧ M.Inc v f) → c e ≠ c f := by
    intro k
    constructor
    · rintro ⟨C⟩
      exact ⟨C, fun e f hne hv => C.valid (M.lineGraph_adj.2 ⟨hne, hv⟩)⟩
    · rintro ⟨c, hc⟩
      exact ⟨SimpleGraph.Coloring.mk c fun h =>
        hc _ _ (M.lineGraph_adj.1 h).1 (M.lineGraph_adj.1 h).2⟩
  refine ⟨fun k => ?_, ?_, ?_⟩
  · rw [← hcol, ← SimpleGraph.chromaticNumber_le_iff_colorable, hm, hidx]
    exact Nat.cast_le.symm
  · simpa [Nat.card_eq_fintype_card] using SimpleGraph.colorable_of_fintype M.lineGraph
  · rw [hidx, ← SimpleGraph.chromaticNumber_eq_zero_iff, hm]
    exact Nat.cast_eq_zero.symm

end MathlibExt.GraphTheory.ChromaticIndexWanted
