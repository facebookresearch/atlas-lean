/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.FirstExitWalk

/-! # Disjoint witnesses for the finite-window first-exit bound -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ProductBondPercolation StatMech SimpleGraph

private theorem three_witnesses {E : Type*} {P Q R : Set (E → Bool)}
    {a b : List E} {e : E} {ω : E → Bool} (hn : (a ++ e :: b).Nodup)
    (hp : OccursOn P {z | z ∈ a} ω) (hq : OccursOn Q {e} ω) (hr : OccursOn R {z | z ∈ b} ω) :
    ω ∈ disjointOccurrence P (disjointOccurrence Q R) := by
  let B := {z | z ∈ b}
  refine ⟨{z | z ∈ a}, {e} ∪ B, Set.disjoint_left.mpr ?_, hp, fun η hη => ?_⟩
  · intro z hz hrest
    have hs : z ∈ e :: b := List.mem_cons.mpr hrest
    exact (List.nodup_append.mp hn).2.2 z hz z hs rfl
  · refine ⟨{e}, B, Set.disjoint_singleton_left.mpr
        (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1,
      fun ω' hω' => hq ω' (agreeOn_trans (agreeOn_mono Set.subset_union_left hη) hω'),
      fun ω' hω' => hr ω' (agreeOn_trans (agreeOn_mono Set.subset_union_right hη) hω')⟩

/-- **Disjoint first exit.** When an open path in a finite edge window starts in $S$ and ends
outside $S$, some outward edge has three disjoint witnesses: a connection inside $S$ to its
tail, the open edge itself, and a window connection from its head to the destination.

Source: Local proof for the first-exit argument for finite susceptibility; see [H. Duminil-Copin
and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli percolation
and the Ising model* (§1.4, Lemma 1.5)][DuminilCopinTassion2016Sharpness] for the surrounding
result. -/
theorem first_exit_disjoint {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (F : Finset (Sym2 V)) (S : Finset V) {o t : V} (ho : o ∈ S) (ht : t ∉ S) :
    windowConnection G F o t ⊆ ⋃ e ∈ boundaryPairs G S,
      disjointOccurrence (windowConnection G S.sym2 o e.1)
        (disjointOccurrence {ω | ω s(e.1, e.2) = true} (windowConnection G F e.2 t)) := by
  classical
  intro ω hω
  obtain ⟨w, hw⟩ := hω.exists_isPath
  obtain ⟨x, y, pre, hxy, post, hx, hy, hpre, heq⟩ := split_first_exit w (S : Set V) ho ht
  have he : s(x,y) ∈ (openSubgraph G ω ⊓ fromEdgeSet (F : Set (Sym2 V))).edgeSet := hxy
  obtain ⟨hg, hopen, _⟩ := mem_window_edges.mp he
  refine Set.mem_iUnion.mpr ⟨(x,y), Set.mem_iUnion.mpr
    ⟨mem_boundaryPairs.mpr ⟨hx, hg, hy⟩, ?_⟩⟩
  have hn := hw.isTrail.edges_nodup
  rw [heq, Walk.edges_append, Walk.edges_cons] at hn
  apply three_witnesses hn
  · apply walk_witnesses_window pre
    intro edge he'
    obtain ⟨hG, hω, _⟩ := mem_window_edges.mp (pre.edges_subset_edgeSet he')
    exact ⟨hG, hω, Finset.mem_sym2_iff.mpr
      (fun z hz => hpre z (Walk.mem_support_of_mem_edges he' hz))⟩
  · intro η hη
    exact (hη _ rfl).trans hopen
  · exact walk_witnesses_window post fun edge h => mem_window_edges.mp (post.edges_subset_edgeSet h)

end MathlibExt.Probability.PercolationLocality
