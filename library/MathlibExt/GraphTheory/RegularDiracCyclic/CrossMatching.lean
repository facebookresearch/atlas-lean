/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Nat.Sqrt
import MathlibExt.Combinatorics.SimpleGraph.KonigMatchingCover
import MathlibExt.GraphTheory.RegularDiracCyclic.BalancedCut

/-!
# Crossing matchings in regular Dirac graphs

A vertex cover of the edges across a cut either contains a whole part or separates two
nonempty sets. The separator bound and Kőnig’s theorem give the matching.
-/

namespace SimpleGraph

open Finset

/-- Every cut of an `(n+1)`-regular graph of order `2n` has a crossing matching with at least
the minimum of `⌊√n⌋` and the two part sizes in edges.

Source: [N. Draganić, P. Keevash and A. Müyesser, *Cyclic subsets in regular Dirac graphs*
(Lemma 3.6)][draganic2025cyclic] gives a crossing matching of order `√n` for large parts. -/
public theorem exists_large_crossing_matching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hm : Fintype.card V = 2 * n)
    (hreg : ∀ v, G.degree v = n + 1)
    (A : Finset V) : ∃ M : (G.between (A : Set V) (A : Set V)ᶜ).Subgraph, M.IsMatching ∧
      min n.sqrt (min A.card Aᶜ.card) ≤ M.edgeSet.ncard := by
  classical
  let H := G.between (A : Set V) (A : Set V)ᶜ
  obtain ⟨M, C, hM, hC, heq⟩ :=
    MathlibExt.Combinatorics.SimpleGraph.KonigMatchingCoverWanted.konig_matching_cover_general H
      (G.between_isBipartite disjoint_compl_right)
  refine ⟨M, hM, ?_⟩
  rw [heq]
  by_contra! hsmall
  have hc : C.toFinset.card = C.ncard := (Set.toFinset_card C).trans (Set.fintypeCard_eq_ncard C)
  have hx : (A \ C.toFinset).Nonempty := sdiff_nonempty.mpr (fun h ↦ by
    have hh := card_le_card h
    omega)
  have hy : (Aᶜ \ C.toFinset).Nonempty := sdiff_nonempty.mpr (fun h ↦ by
    have hh := card_le_card h
    omega)
  have hd : Disjoint (A \ C.toFinset) (Aᶜ \ C.toFinset) :=
    disjoint_compl_right.mono sdiff_subset sdiff_subset
  have sep : n.sqrt ≤ ((A \ C.toFinset) ∪ (Aᶜ \ C.toFinset))ᶜ.card := by
    apply G.sqrt_le_card_separator_of_regular hm hreg hd hx hy
    intro x hx y hy hxy
    obtain ⟨hxA, hxC⟩ := mem_sdiff.mp hx
    obtain ⟨hyA, hyC⟩ := mem_sdiff.mp hy
    have hH : H.Adj x y := ⟨hxy, Or.inl ⟨hxA, mem_compl.mp hyA⟩⟩
    exact (hC hH).elim (fun h ↦ hxC (Set.mem_toFinset.mpr h))
      (fun h ↦ hyC (Set.mem_toFinset.mpr h))
  have hs : ((A \ C.toFinset) ∪ (Aᶜ \ C.toFinset))ᶜ = C.toFinset := by
    ext z
    simp only [mem_compl, mem_union, mem_sdiff, Set.mem_toFinset]
    tauto
  rw [hs] at sep
  omega

end SimpleGraph
