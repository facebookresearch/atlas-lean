/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.KramersWannierGeneral
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!

# Even subgraphs of trivalent graphs are disjoint cycles

In a graph of maximal degree three, every even subgraph is a disjoint union of simple cycles.

## i. Overview

An even subgraph `F` of a graph with all degrees at most `3` has all degrees in `{0, 2}`, so the
subgraph spanned by `F` is a disjoint union of cycles (Mathlib's `SimpleGraph.IsCycles`). Each
component with an edge carries a simple closed walk, and `F` is the disjoint union of the edge sets
of finitely many simple cycles. Conversely the edge set of a simple cycle is even.

## ii. Key results

- `ons_edgeSubgraph` : the subgraph spanned by an edge set
- `ons_isCycles_of_trivalent_even` : even subgraphs of trivalent graphs are unions of cycles
- `ons_trivalent_even_cycle_decomposition` : decomposition into finitely many simple cycles

## iii. Table of contents

- A. The subgraph spanned by an edge set
- B. Cycle decomposition

## iv. References

- None; the material is standard.

-/

@[expose] public section

namespace StatMech.Onsager

open Finset SimpleGraph
open StatMech.Ising

universe u

section

variable {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## A. The subgraph spanned by an edge set -/

/-- The simple graph on `V` whose edges are the non-loop elements of `F`; this is
`SimpleGraph.fromEdgeSet F`. -/
def ons_edgeSubgraph (F : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (F : Set (Sym2 V))

/-- Decidable adjacency of the spanned subgraph. -/
instance ons_edgeSubgraph_decidableAdj (F : Finset (Sym2 V)) :
    DecidableRel (ons_edgeSubgraph F).Adj := by
  dsimp [ons_edgeSubgraph]
  infer_instance

omit [DecidableEq V] in
lemma ons_evenSubgraph_disjoint_diag (F : Finset (Sym2 V))
    (hFsub : F ⊆ G.edgeFinset) :
    Disjoint (F : Set (Sym2 V)) Sym2.diagSet := by
  rw [Set.disjoint_left]
  intro e heF hediag
  have heG : e ∈ G.edgeSet := by
    rw [← SimpleGraph.coe_edgeFinset]
    exact hFsub heF
  exact (G.not_isDiag_of_mem_edgeSet heG) (by simpa [Sym2.mem_diagSet] using hediag)

omit [DecidableEq V] in
lemma ons_edgeSubgraph_edgeSet (F : Finset (Sym2 V))
    (hFsub : F ⊆ G.edgeFinset) :
    (ons_edgeSubgraph F).edgeSet = (F : Set (Sym2 V)) := by
  rw [ons_edgeSubgraph, SimpleGraph.edgeSet_fromEdgeSet,
    sdiff_eq_left.mpr (ons_evenSubgraph_disjoint_diag G F hFsub)]

lemma ons_edgeSubgraph_edgeFinset (F : Finset (Sym2 V))
    (hFsub : F ⊆ G.edgeFinset) :
    (ons_edgeSubgraph F).edgeFinset = F := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, ons_edgeSubgraph_edgeSet G F hFsub]
  rfl

lemma ons_incCount_eq_edgeSubgraph_degree (F : Finset (Sym2 V))
    (hFsub : F ⊆ G.edgeFinset) (v : V) :
    incCount F v = (ons_edgeSubgraph F).degree v := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree,
    SimpleGraph.incidenceFinset_eq_filter,
    ons_edgeSubgraph_edgeFinset G F hFsub]
  rfl

omit [DecidableEq V] in
lemma ons_edgeSubgraph_le (F : Finset (Sym2 V))
    (hFsub : F ⊆ G.edgeFinset) :
    ons_edgeSubgraph F ≤ G := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet, ons_edgeSubgraph_edgeSet G F hFsub,
    ← SimpleGraph.coe_edgeFinset]
  exact_mod_cast hFsub

/-! ## B. Cycle decomposition -/

/-- An even subgraph of `G` is a subset of the edge set of `G`. -/
private lemma ons_subset_of_mem_evenSubgraphs {F : Finset (Sym2 V)}
    (hF : F ∈ evenSubgraphs G) : F ⊆ G.edgeFinset :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1

lemma ons_isCycles_of_trivalent_even (hdeg : ∀ v, G.degree v ≤ 3)
    (F : Finset (Sym2 V)) (hF : F ∈ evenSubgraphs G) :
    (ons_edgeSubgraph F).IsCycles := by
  have hFsub : F ⊆ G.edgeFinset := ons_subset_of_mem_evenSubgraphs G hF
  intro v hv
  have hinc := ons_incCount_eq_edgeSubgraph_degree G F hFsub v
  have hpos : 0 < (ons_edgeSubgraph F).degree v :=
    SimpleGraph.degree_pos_iff_nonempty.mpr hv
  have hle : incCount F v ≤ 3 := by
    rw [hinc]
    exact (SimpleGraph.degree_le_of_le (ons_edgeSubgraph_le G F hFsub)).trans (hdeg v)
  obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hF).2 v
  rw [SimpleGraph.ncard_neighborSet, ← hinc]
  omega

lemma ons_trivalent_even_component_cycle (hdeg : ∀ v, G.degree v ≤ 3)
    (F : Finset (Sym2 V)) (hF : F ∈ evenSubgraphs G)
    (c : (ons_edgeSubgraph F).ConnectedComponent) {v : V}
    (hv : v ∈ c.supp) (hn : ((ons_edgeSubgraph F).neighborSet v).Nonempty) :
    ∃ p : (ons_edgeSubgraph F).Walk v v,
      p.IsCycle ∧ p.toSubgraph.verts = c.supp := by
  exact SimpleGraph.IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (ons_isCycles_of_trivalent_even G hdeg F hF) hv hn

/-- For `F ⊆ G.edgeFinset`, the edges of a walk in the spanned subgraph `ons_edgeSubgraph F`,
viewed as a walk in `G`, lie in `F`. -/
private lemma ons_mapLe_edges_subset (F : Finset (Sym2 V)) (hFsub : F ⊆ G.edgeFinset)
    {u w : V} (q : (ons_edgeSubgraph F).Walk u w) :
    (q.mapLe (ons_edgeSubgraph_le G F hFsub)).edges.toFinset ⊆ F := by
  intro e he
  rw [q.edges_mapLe_eq_edges, List.mem_toFinset] at he
  have heH : e ∈ (ons_edgeSubgraph F).edgeSet := q.edges_subset_edgeSet he
  rw [ons_edgeSubgraph_edgeSet G F hFsub] at heH
  exact heH

lemma ons_trivalent_even_exists_cycle (hdeg : ∀ v, G.degree v ≤ 3)
    (F : Finset (Sym2 V)) (hF : F ∈ evenSubgraphs G) (hne : F.Nonempty) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.edges.toFinset ⊆ F := by
  obtain ⟨e, heF⟩ := hne
  obtain ⟨a, b⟩ := e
  have hFsub : F ⊆ G.edgeFinset := ons_subset_of_mem_evenSubgraphs G hF
  have habH : (ons_edgeSubgraph F).Adj a b := by
    rw [← SimpleGraph.mem_edgeSet, ons_edgeSubgraph_edgeSet G F hFsub]
    exact heF
  let c := (ons_edgeSubgraph F).connectedComponentMk a
  obtain ⟨q, hqcycle, _⟩ := ons_trivalent_even_component_cycle G hdeg F hF c
    (by rfl) ⟨b, habH⟩
  let p : G.Walk a a := q.mapLe (ons_edgeSubgraph_le G F hFsub)
  refine ⟨a, p, ?_, ?_⟩
  · simpa [p] using hqcycle.mapLe (ons_edgeSubgraph_le G F hFsub)
  · exact ons_mapLe_edges_subset G F hFsub q

lemma ons_cycle_edges_evenSubgraph {v : V} (p : G.Walk v v)
    (hp : p.IsCycle) :
    p.edges.toFinset ∈ evenSubgraphs G := by
  let F := p.edges.toFinset
  have hFsub : F ⊆ G.edgeFinset := by
    intro edge hedge
    rw [SimpleGraph.mem_edgeFinset]
    exact p.edges_subset_edgeSet (List.mem_toFinset.mp hedge)
  have hgraph : ons_edgeSubgraph F = p.toSubgraph.spanningCoe := by
    ext a b
    rw [ons_edgeSubgraph, SimpleGraph.fromEdgeSet_adj,
      SimpleGraph.Subgraph.spanningCoe_adj,
      SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
    constructor
    · rintro ⟨hab, _⟩
      exact List.mem_toFinset.mp hab
    · intro hab
      refine ⟨List.mem_toFinset.mpr hab, ?_⟩
      have hadj : G.Adj a b := by
        rw [← SimpleGraph.mem_edgeSet]
        exact p.edges_subset_edgeSet hab
      exact hadj.ne
  have hcyc : (ons_edgeSubgraph F).IsCycles := by
    rw [hgraph]
    exact hp.isCycles_spanningCoe_toSubgraph
  rw [evenSubgraphs, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨hFsub, ?_⟩
  intro w
  rw [ons_incCount_eq_edgeSubgraph_degree G F hFsub w]
  by_cases hn : ((ons_edgeSubgraph F).neighborSet w).Nonempty
  · have hcard : (ons_edgeSubgraph F).degree w = 2 := by
      rw [← SimpleGraph.ncard_neighborSet]
      exact hcyc hn
    rw [hcard]
    exact even_two
  · have hzero : (ons_edgeSubgraph F).degree w = 0 := by
      have hnotpos : ¬ 0 < (ons_edgeSubgraph F).degree w := by
        rwa [SimpleGraph.degree_pos_iff_nonempty]
      omega
    rw [hzero]
    exact ⟨0, by simp⟩

lemma ons_trivalent_even_cycle_decomposition (hdeg : ∀ v, G.degree v ≤ 3)
    (F : Finset (Sym2 V)) (hF : F ∈ evenSubgraphs G) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι)
      (base : ι → V) (p : (i : ι) → G.Walk (base i) (base i)),
      (∀ i, (p i).IsCycle) ∧
      F = Finset.univ.biUnion (fun i => (p i).edges.toFinset) ∧
      ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
        (fun i => (p i).edges.toFinset) ∧
      ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
        (fun i => (p i).toSubgraph.verts) := by
  classical
  let H := ons_edgeSubgraph F
  have hFsub : F ⊆ G.edgeFinset := ons_subset_of_mem_evenSubgraphs G hF
  have hHG : H ≤ G := by simpa [H] using ons_edgeSubgraph_le G F hFsub
  have hcyc : H.IsCycles := by
    simpa [H] using ons_isCycles_of_trivalent_even G hdeg F hF
  let ι := {c : H.ConnectedComponent //
    ∃ v : V, v ∈ c.supp ∧ (H.neighborSet v).Nonempty}
  let : Fintype ι := Fintype.ofFinite ι
  let : DecidableEq ι := Classical.decEq ι
  choose base hbase using fun c : ι => c.property
  have hex : ∀ c : ι, ∃ q : H.Walk (base c) (base c),
      q.IsCycle ∧ q.toSubgraph.verts = c.1.supp := by
    intro c
    exact hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (hbase c).1 (hbase c).2
  choose q hq using hex
  let p : (c : ι) → G.Walk (base c) (base c) := fun c => (q c).mapLe hHG
  -- a vertex of the cycle `p c` lies in the component `c`
  have hsupp : ∀ (c : ι) (v : V), v ∈ (p c).support → v ∈ c.1.supp := by
    intro c v hv
    rw [(q c).support_mapLe_eq_support hHG, ← SimpleGraph.Walk.mem_verts_toSubgraph,
      (hq c).2] at hv
    exact hv
  have hvert : ∀ c d : ι, c ≠ d → Disjoint (p c).toSubgraph.verts (p d).toSubgraph.verts := by
    intro c d hcd
    rw [Set.disjoint_left]
    intro v hvc hvd
    rw [SimpleGraph.Walk.mem_verts_toSubgraph] at hvc hvd
    exact hcd (Subtype.ext
      (ConnectedComponent.eq_of_common_vertex (hsupp c v hvc) (hsupp d v hvd)))
  refine ⟨ι, inferInstance, inferInstance, base, p, ?_, ?_, ?_, ?_⟩
  · intro c
    simpa [p] using (hq c).1.mapLe hHG
  · apply Finset.ext
    intro e
    constructor
    · intro heF
      obtain ⟨a, b⟩ := e
      have habH : H.Adj a b := by
        rw [← SimpleGraph.mem_edgeSet, show H.edgeSet = (F : Set (Sym2 V)) by
          simpa [H] using ons_edgeSubgraph_edgeSet G F hFsub]
        exact heF
      let c : ι := ⟨H.connectedComponentMk a,
        ⟨a, by rfl, ⟨b, habH⟩⟩⟩
      have haVert : a ∈ (q c).toSubgraph.verts := by
        rw [(hq c).2]
        rfl
      have habq : (q c).toSubgraph.Adj a b :=
        ((hq c).1.adj_toSubgraph_iff_of_isCycles hcyc haVert b).mpr habH
      rw [Finset.mem_biUnion]
      refine ⟨c, Finset.mem_univ _, ?_⟩
      change s(a, b) ∈ (p c).edges.toFinset
      rw [show (p c).edges = (q c).edges from (q c).edges_mapLe_eq_edges hHG]
      rw [List.mem_toFinset, ← (q c).mem_edges_toSubgraph,
        SimpleGraph.Subgraph.mem_edgeSet]
      exact habq
    · intro he
      rw [Finset.mem_biUnion] at he
      obtain ⟨c, _, hec⟩ := he
      exact ons_mapLe_edges_subset G F hFsub (q c) hec
  · intro c _ d _ hcd
    change Disjoint (p c).edges.toFinset (p d).edges.toFinset
    rw [Finset.disjoint_left]
    intro e hec hed
    obtain ⟨a, b⟩ := e
    have hac := (p c).fst_mem_support_of_mem_edges (List.mem_toFinset.mp hec)
    have had := (p d).fst_mem_support_of_mem_edges (List.mem_toFinset.mp hed)
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph] at hac had
    exact Set.disjoint_left.mp (hvert c d hcd) hac had
  · intro c _ d _ hcd
    exact hvert c d hcd

end

end StatMech.Onsager
