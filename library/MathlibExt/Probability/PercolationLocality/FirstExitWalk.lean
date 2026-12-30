/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.BoundaryFlux
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-! # Edge witnesses for paths leaving a finite set -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph ProductBondPercolation StatMech

variable {V : Type*} {G H : SimpleGraph V} {o t : V}

/-- **Walk decomposition at the first exit.** A walk starting inside a set $S$ and ending outside
is a prefix inside the set followed by an outward edge and the remaining walk.

Source: Local proof for the first-exit argument for finite susceptibility; see [H. Duminil-Copin
and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli percolation
and the Ising model* (§1.4, Lemma 1.5)][DuminilCopinTassion2016Sharpness] for the surrounding
result. -/
theorem split_first_exit (p : H.Walk o t) (S : Set V) (ho : o ∈ S) (ht : t ∉ S) :
    ∃ (x y : V) (a : H.Walk o x) (e : H.Adj x y) (b : H.Walk y t),
      x ∈ S ∧ y ∉ S ∧ (∀ z ∈ a.support, z ∈ S) ∧ p = a.append (b.cons e) := by
  induction p with
  | nil => exact (ht ho).elim
  | @cons u v w huv p ih =>
    by_cases hv : v ∈ S
    · obtain ⟨x, y, a, e, b, hx, hy, ha, he⟩ := ih hv ht
      refine ⟨x, y, a.cons huv, e, b, hx, hy, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ho
        · exact ha z hz
      · rw [he]; rfl
    · refine ⟨u, v, .nil, huv, p, ho, hv, ?_, rfl⟩
      intro z hz
      exact (List.mem_singleton.mp hz : z = u).symm ▸ ho

/-- **Open window edge membership.** An edge of the open graph restricted to $F$ is exactly
an edge of the original graph that belongs to $F$ and whose Bernoulli coordinate is open.

Source: Local proof for the first-exit argument for finite susceptibility; see [H. Duminil-Copin
and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli percolation
and the Ising model* (§1.4, Lemma 1.5)][DuminilCopinTassion2016Sharpness] for the surrounding
result. -/
theorem mem_window_edges {ω : Sym2 V → Bool} {F : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ (openSubgraph G ω ⊓ fromEdgeSet (F : Set (Sym2 V))).edgeSet ↔
      e ∈ G.edgeSet ∧ ω e = true ∧ e ∈ F := by
  simp only [openSubgraph, edgeSet_inf, edgeSet_fromEdgeSet, Set.mem_inter_iff,
    Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · exact fun ⟨⟨⟨hw, _⟩, hg⟩, hF, _⟩ => ⟨hg, hw, hF⟩
  · exact fun ⟨hg, hw, hF⟩ => ⟨⟨⟨hw, G.edgeSet_subset_compl_diagSet hg⟩, hg⟩,
      hF, G.edgeSet_subset_compl_diagSet hg⟩

/-- **Path edges witness connection.** If every edge of a walk belongs to a finite window $F$, is
a graph edge, and is open, agreeing on those edges suffices to preserve the connection.

Source: Local proof for the first-exit argument for finite susceptibility; see [H. Duminil-Copin
and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli percolation
and the Ising model* (§1.4, Lemma 1.5)][DuminilCopinTassion2016Sharpness] for the surrounding
result. -/
theorem walk_witnesses_window {ω : Sym2 V → Bool} {F : Finset (Sym2 V)}
    (p : H.Walk o t) (h : ∀ e ∈ p.edges, e ∈ G.edgeSet ∧ ω e = true ∧ e ∈ F) :
    OccursOn (windowConnection G F o t) {e | e ∈ p.edges} ω := by
  intro η hagree
  refine ⟨p.transfer _ (fun e he => mem_window_edges.mpr ?_)⟩
  obtain ⟨hg, hw, hf⟩ := h e he
  exact ⟨hg, (hagree e he).trans hw, hf⟩

end MathlibExt.Probability.PercolationLocality
