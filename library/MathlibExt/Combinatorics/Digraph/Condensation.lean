/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Order.Antisymmetrization
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Condensation of a directed graph

The vertices of the condensation are classes for mutual reachability. There is an edge from
`A` to `B` when the classes are distinct and **some** edge of the original graph joins a
representative of `A` to a representative of `B`. By contrast, `A` reaches `B` precisely when
**every** representative of `A` reaches **every** representative of `B` in the original graph.

We use `Antisymmetrization` of `Relation.ReflTransGen G.Adj`, the mutual reachability relation
used by `Digraph.IsTerminalComponent`. This keeps the digraph an explicit parameter rather than
putting a quiver instance on its vertex type.
-/

@[expose] public section

namespace Digraph

open Relation

variable {V : Type*} (G : Digraph V)

/-- The strongly connected components of a directed graph, obtained by identifying vertices
that reach each other by walks of length at least zero. -/
abbrev StrongComponent := Antisymmetrization V (ReflTransGen G.Adj)

/-- The strongly connected component containing a vertex. -/
def strongComponentOf (a : V) : G.StrongComponent := toAntisymmetrization (ReflTransGen G.Adj) a

/-- Two vertices belong to the same component exactly when each can reach the other. -/
theorem strongComponentOf_eq_iff {a b : V} : G.strongComponentOf a = G.strongComponentOf b ↔
    ReflTransGen G.Adj a b ∧ ReflTransGen G.Adj b a :=
  toAntisymmetrization_eq (ReflTransGen G.Adj) a b

/-- The condensation has an edge from `A` to `B` if `A ≠ B` and some edge of the original
graph goes from a vertex of `A` to a vertex of `B`. Internal edges disappear, including loops. -/
def condensation : Digraph G.StrongComponent where
  Adj A B := A ≠ B ∧ ∃ a b, G.strongComponentOf a = A ∧ G.strongComponentOf b = B ∧ G.Adj a b

private theorem reaches_of_condensation {A B : G.StrongComponent}
    (h : ReflTransGen G.condensation.Adj A B) {a b : V}
    (ha : G.strongComponentOf a = A) (hb : G.strongComponentOf b = B) : ReflTransGen G.Adj a b := by
  induction h generalizing a b with
  | refl => exact (G.strongComponentOf_eq_iff.mp (ha.trans hb.symm)).1
  | tail _ edge ih =>
    obtain ⟨-, u, v, hu, hv, huv⟩ := edge
    exact ((ih ha hu).tail huv).trans (G.strongComponentOf_eq_iff.mp (hv.trans hb.symm)).1

/-- Reachability of components is precisely reachability between any given representatives. -/
theorem condensation_reachable_iff {a b : V} :
    ReflTransGen G.condensation.Adj (G.strongComponentOf a) (G.strongComponentOf b) ↔
      ReflTransGen G.Adj a b := by
  refine ⟨fun h => G.reaches_of_condensation h rfl rfl,
    ReflTransGen.lift' (p := G.condensation.Adj) G.strongComponentOf ?_ a b⟩
  intro u v e
  change ReflTransGen G.condensation.Adj (G.strongComponentOf u) (G.strongComponentOf v)
  by_cases huv : G.strongComponentOf u = G.strongComponentOf v
  · exact huv ▸ ReflTransGen.refl
  · exact .single ⟨huv, u, v, rfl, rfl, e⟩

/-- Mutual reachability in the condensation forces equality, even for infinite digraphs. -/
theorem condensation_reachable_antisymm {A B : G.StrongComponent}
    (hab : ReflTransGen G.condensation.Adj A B) (hba : ReflTransGen G.condensation.Adj B A) :
    A = B := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep A
  obtain ⟨b, rfl⟩ := Quotient.exists_rep B
  exact G.strongComponentOf_eq_iff.mpr
    ⟨G.condensation_reachable_iff.mp hab, G.condensation_reachable_iff.mp hba⟩

/-- No positive-length directed walk in the condensation returns to its starting component. -/
theorem condensation_isAcyclic : G.condensation.IsAcyclic := by
  intro A h
  obtain ⟨B, hAB, hBA⟩ := TransGen.head'_iff.mp h
  exact hAB.1 (G.condensation_reachable_antisymm (.single hAB) hBA)

/-- The vertices along any chain of condensation edges are pairwise distinct; finiteness is
not required. -/
theorem condensation_chain_nodup {p : List G.StrongComponent}
    (hp : p.IsChain G.condensation.Adj) : p.Nodup := by
  have htr : IsTrans G.StrongComponent (TransGen G.condensation.Adj) :=
    ⟨fun _ _ _ => TransGen.trans⟩
  have h : p.Pairwise (TransGen G.condensation.Adj) :=
    List.isChain_iff_pairwise.mp (hp.imp fun _ _ e => TransGen.single e)
  change p.Pairwise (· ≠ ·)
  exact h.imp fun {x y} hxy (heq : x = y) => G.condensation_isAcyclic _ (heq ▸ hxy)

/-- In a finite graph a chain in the condensation has at most one entry per component. -/
theorem condensation_chain_length_le [Finite V] {p : List G.StrongComponent}
    (hp : p.IsChain G.condensation.Adj) : p.length ≤ Nat.card G.StrongComponent := by
  let : Finite G.StrongComponent := Finite.of_surjective G.strongComponentOf Quotient.exists_rep
  let := Fintype.ofFinite G.StrongComponent
  rw [Nat.card_eq_fintype_card]
  exact (G.condensation_chain_nodup hp).length_le_card

end Digraph
