/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.HypercubicLattice
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.PlanarDual
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.PlanarFaceGeometric
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanOuterFaceUnique
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.CycleRank
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.EulerGeneral
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanCycleRank

/-!
# Adding one edge to a subgraph of `ℤ²` and its region graph

Adding the edge `{p, q}` to a graph `G` of the square lattice removes one edge, `crossEdge s(p, q)`,
from its region graph. Removing one edge from a graph either keeps its number of components or
increases it by one, according to whether the edge lies on a cycle. These are the inductive steps
for counting regions edge by edge.

## Main results

* `StatMech.Lattice.jsf_regionGraph_sup_edge`: the region graph of `G ⊔ edge p q` is the region
  graph of `G` with `crossEdge s(p, q)` deleted.
* `StatMech.Lattice.jsf_dual_delete_dichotomy`: the component count of the region graph changes by
  zero or one when an edge is added.
-/

@[expose] public section

open SimpleGraph Set

namespace StatMech

namespace Lattice

theorem jsf_mem_edgeSet_edge {p q : Site 2} (hpq : p ≠ q) (e : Sym2 (Site 2)) :
    e ∈ (edge p q).edgeSet ↔ e = s(p, q) := by
  obtain ⟨x, y⟩ := e
  rw [SimpleGraph.mem_edgeSet, edge_adj]
  constructor
  · rintro ⟨h, _⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [Sym2.eq_swap]
  · intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl ⟨rfl, rfl⟩, hpq⟩
    · exact ⟨Or.inr ⟨rfl, rfl⟩, hpq.symm⟩

theorem jsf_regionGraph_sup_edge (G : SimpleGraph (Site 2)) {p q : Site 2} (hpq : p ≠ q) :
    regionGraph (G ⊔ edge p q) = (regionGraph G).deleteEdges {crossEdge s(p, q)} := by
  ext f g
  rw [regionGraph_adj, deleteEdges_adj, regionGraph_adj]
  rw [SimpleGraph.edgeSet_sup, Set.mem_union, not_or]
  have hkey : crossEdge.symm s(f, g) ∈ (edge p q).edgeSet ↔ s(f, g) = crossEdge s(p, q) := by
    rw [jsf_mem_edgeSet_edge hpq, Equiv.symm_apply_eq]
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hadj, hnG, hnE⟩
    exact ⟨⟨hadj, hnG⟩, fun heq => hnE (hkey.mpr heq)⟩
  · rintro ⟨⟨hadj, hnG⟩, hne⟩
    exact ⟨hadj, hnG, fun hE => hne (hkey.mp hE)⟩

theorem jsf_regionGraph_bot :
    regionGraph (⊥ : SimpleGraph (Site 2)) = hypercubicLattice 2 := by
  ext f g
  rw [regionGraph_adj, SimpleGraph.edgeSet_bot]
  simp

theorem jsf_dual_delete_dichotomy (G : SimpleGraph (Site 2)) {p q f g : Site 2}
    [Finite (regionGraph (G ⊔ edge p q)).ConnectedComponent]
    (hpq : p ≠ q)
    (hfg : crossEdge s(p, q) = s(f, g)) (hpres : crossEdge s(p, q) ∈ (regionGraph G).edgeSet) :
    (((regionGraph G).deleteEdges {crossEdge s(p, q)}).Reachable f g →
        Nat.card (regionGraph (G ⊔ edge p q)).ConnectedComponent
          = Nat.card (regionGraph G).ConnectedComponent) ∧
      (¬ ((regionGraph G).deleteEdges {crossEdge s(p, q)}).Reachable f g →
        Nat.card (regionGraph (G ⊔ edge p q)).ConnectedComponent
          = Nat.card (regionGraph G).ConnectedComponent + 1) := by
  classical
  set RG := regionGraph G with hRG
  set RGdel := RG.deleteEdges {crossEdge s(p, q)} with hRGdel_def
  have hRGdel : regionGraph (G ⊔ edge p q) = RGdel :=
    jsf_regionGraph_sup_edge G hpq
  have hfinDel : Finite RGdel.ConnectedComponent :=
    hRGdel ▸ (inferInstance : Finite (regionGraph (G ⊔ edge p q)).ConnectedComponent)
  have hpres' : s(f, g) ∈ RG.edgeSet := by rw [hfg] at hpres; exact hpres
  have hdecomp : RG = RGdel ⊔ edge f g := by
    rw [hRGdel_def, hfg]
    exact deleteEdges_sup_edge_eq RG f g (by rw [← hfg]; exact hpres)
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · rw [hRGdel]
    have hkeep := card_components_sup_edge_of_reachable RGdel f g hr
    conv_rhs => rw [hdecomp]
    exact hkeep.symm
  · rw [hRGdel]
    have hmerge := jsf_card_components_sup_edge_merge RGdel (a := f) (b := g) hr
    rw [hdecomp]
    omega

end Lattice

end StatMech
