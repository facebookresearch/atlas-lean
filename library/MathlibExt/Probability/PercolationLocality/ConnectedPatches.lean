/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Reaching one of two disjoint connected sets without passing through the other -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph

/-- **Restriction of bonds to a vertex set.** Keep exactly the edges with both endpoints in $S$;
retain all other vertices as isolated points.

Source: Local definition for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def withinGraph {V : Type*} (G : SimpleGraph V) (S : Set V) : SimpleGraph V :=
  G ⊓ fromEdgeSet S.sym2

/-- **Adjacency in the restriction.** Two vertices remain adjacent exactly when they were
adjacent in the original graph and both lie in the retained set $S$.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem withinGraph_adj {V : Type*} {G : SimpleGraph V} {S : Set V} {x y : V} :
    (withinGraph G S).Adj x y ↔ G.Adj x y ∧ x ∈ S ∧ y ∈ S := by
  simp only [withinGraph, inf_adj, fromEdgeSet_adj, Set.mk_mem_sym2_iff]
  exact ⟨fun ⟨ha, hs, _⟩ => ⟨ha, hs⟩, fun ⟨ha, hs⟩ => ⟨ha, hs, ha.ne⟩⟩

/-- **A connected patch viewed from a representative.** Every vertex $x$ of the patch can reach
its representative using only bonds internal to the patch, which contains the representative.

Source: Local definition for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def ConnectedPatch {V : Type*} (G : SimpleGraph V) (S : Set V) (a : V) : Prop :=
  a ∈ S ∧ ∀ x ∈ S, (withinGraph G S).Reachable x a

/-- **Two disjoint connected patches.** From a vertex reaching the first patch in the ambient
graph $G$, one can reach the representative of one of the patches without meeting the other. No
assumption is made about paths internal to the complement of either patch.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem reaches_one_patch {V : Type*} {G : SimpleGraph V} {A B : Set V} {a b u : V}
    (hd : Disjoint A B) (hA : ConnectedPatch G A a) (hB : ConnectedPatch G B b)
    (hu : G.Reachable u a) :
    (withinGraph G Bᶜ).Reachable u a ∨ (withinGraph G Aᶜ).Reachable u b := by
  have sub {S T : Set V} (h : Disjoint S T) : withinGraph G S ≤ withinGraph G Tᶜ := by
    intro x y hxy
    obtain ⟨he, hx, hy⟩ := withinGraph_adj.mp hxy
    exact withinGraph_adj.mpr ⟨he, Set.disjoint_left.mp h hx, Set.disjoint_left.mp h hy⟩
  have inA {x : V} (hx : x ∈ A) := (hA.2 x hx).mono (sub hd)
  have inB {x : V} (hx : x ∈ B) := (hB.2 x hx).mono (sub hd.symm)
  obtain ⟨w⟩ := hu
  have aux {v z : V} (walk : G.Walk v z) (hz : z ∈ A) :
      (withinGraph G Bᶜ).Reachable v a ∨ (withinGraph G Aᶜ).Reachable v b := by
    induction walk with
    | nil => exact Or.inl (inA hz)
    | @cons v x z hvx tail ih =>
      by_cases hvA : v ∈ A
      · exact Or.inl (inA hvA)
      by_cases hvB : v ∈ B
      · exact Or.inr (inB hvB)
      have left (hx : x ∉ B) (hw : (withinGraph G Bᶜ).Reachable x a) :=
        (withinGraph_adj.mpr ⟨hvx, hvB, hx⟩).reachable.trans hw
      have right (hx : x ∉ A) (hw : (withinGraph G Aᶜ).Reachable x b) :=
        (withinGraph_adj.mpr ⟨hvx, hvA, hx⟩).reachable.trans hw
      by_cases hxA : x ∈ A
      · exact Or.inl (left (Set.disjoint_left.mp hd hxA) (inA hxA))
      by_cases hxB : x ∈ B
      · exact Or.inr (right (Set.disjoint_left.mp hd.symm hxB) (inB hxB))
      exact (ih hz).imp (left hxB) (right hxA)
  exact aux w hA.1

attribute [inherit_doc withinGraph] withinGraph.eq_1

end MathlibExt.Probability.PercolationLocality
