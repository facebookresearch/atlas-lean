/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.UnrootedTreeBasedNetworks
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Tests for the three notions of tree-basedness of unrooted networks

* `squareWithLeaves`, a cycle on the vertices `0, 1, 2, 3` with a leaf at `0` and a leaf at `1`.
  Its vertices `2` and `3` have degree `2`, so it is not an unrooted phylogenetic network. It is
  strictly tree-based on its two leaves but not tree-based, so `StrictlyTreeBased.treeBased` needs
  its hypothesis that no vertex has degree `2`. Its Hamiltonian path from one leaf to the other
  makes it loosely tree-based through `looselyTreeBased_pair_iff_exists_isHamiltonian`.
* `completeWithTwoLeaves`, the complete graph on the vertices `0, 1, 2, 3` with the two leaves `4`
  and `5` at `0`. It is an unrooted phylogenetic network on its two leaves with no Hamiltonian path
  between them, so it is not loosely tree-based.
* `binaryTriangle`, a triangle with a leaf at each vertex, a binary network: it is loosely
  tree-based, so by `treeBased_iff_of_encard_le_three` the other two notions hold too.
-/

@[expose] public section

open SimpleGraph Domains.Biology.Phylogenetics.UnrootedTreeBasedNetworks

namespace DomainsTest.Biology.Phylogenetics.UnrootedTreeBasedNetworks

/-! ### A cycle with two leaves -/

/-- The cycle `0 1 2 3` with the leaf `4` at `0` and the leaf `5` at `1`. -/
abbrev squareWithLeaves : SimpleGraph (Fin 6) :=
  fromEdgeSet ↑({s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(0, 4), s(1, 5)} : Finset (Sym2 (Fin 6)))

/-- The path `4 0 3 2 1 5` through every vertex of `squareWithLeaves`. -/
abbrev squarePath : SimpleGraph (Fin 6) :=
  fromEdgeSet ↑({s(4, 0), s(0, 3), s(3, 2), s(2, 1), s(1, 5)} : Finset (Sym2 (Fin 6)))

theorem squareWithLeaves_not_isPhylogeneticNetwork :
    ¬ IsPhylogeneticNetwork squareWithLeaves {4, 5} := fun h => by
  have := h.encard_neighborSet_ne_two 2
  rw [encard_neighborSet] at this
  exact this (by exact_mod_cast (by decide : squareWithLeaves.degree 2 = 2))

theorem squareWithLeaves_strictlyTreeBased : StrictlyTreeBased squareWithLeaves {4, 5} := by
  have hle : ∀ u v, squarePath.Adj u v → squareWithLeaves.Adj u v := by decide
  refine ⟨squarePath, fun u v h => hle u v h, isTree_iff_connected_and_card.mpr ⟨by decide, ?_⟩,
    fun v => ?_, fun u v _ hu => ?_⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
    simp only [edgeFinset, edgeSet_fromEdgeSet, Fin.isValue, Finset.coe_insert,
      Finset.coe_singleton, Set.toFinset_sdiff, Set.toFinset_insert, Set.toFinset_singleton,
      Fintype.card_fin, Nat.reduceEqDiff]
    decide
  · rw [encard_neighborSet, Nat.cast_eq_one]
    simpa using (by decide : ∀ v : Fin 6, squarePath.degree v = 1 ↔ v = 4 ∨ v = 5) v
  · rw [encard_neighborSet] at hu
    exact absurd (by exact_mod_cast hu)
      (Nat.not_le.mpr ((by decide : ∀ u : Fin 6, squareWithLeaves.degree u < 4) u))

theorem squareWithLeaves_not_treeBased : ¬ TreeBased squareWithLeaves {4, 5} := by
  rintro ⟨T, hTN, hT, hX, -, h3⟩
  -- the vertex `2` has degree `2` in `T`, but also degree `2` in `squareWithLeaves`
  have hfin := (T.neighborSet 2).toFinite
  have hle : (T.neighborSet 2).encard ≤ 2 := by
    have := Set.encard_le_encard
      (show T.neighborSet 2 ⊆ squareWithLeaves.neighborSet 2 from fun w hw => hTN hw)
    rw [encard_neighborSet (G := squareWithLeaves)] at this
    exact this.trans (by exact_mod_cast (by decide : squareWithLeaves.degree 2 ≤ 2))
  have h1 : (T.neighborSet 2).encard ≠ 1 := fun h => by
    have := (hX 2).mp h
    simp at this
  have h0 : (T.neighborSet 2).encard ≠ 0 := fun h =>
    hT.connected.preconnected.not_isIsolated 2 fun w hw => Set.encard_ne_zero_of_mem hw h
  have h2 : (T.neighborSet 2).encard = 2 := by
    rw [← hfin.cast_ncard_eq] at hle h1 h0 ⊢
    norm_cast at hle h1 h0 ⊢
    omega
  have := h3 2 h2
  rw [encard_neighborSet] at this
  exact absurd (by exact_mod_cast this : squareWithLeaves.degree 2 = 3) (by decide)

theorem squareWithLeaves_looselyTreeBased : LooselyTreeBased squareWithLeaves {4, 5} := by
  refine (looselyTreeBased_pair_iff_exists_isHamiltonian (by decide)).mpr
    ⟨.cons (by decide : squareWithLeaves.Adj 4 0) <|
      .cons (by decide : squareWithLeaves.Adj 0 3) <|
      .cons (by decide : squareWithLeaves.Adj 3 2) <|
      .cons (by decide : squareWithLeaves.Adj 2 1) <|
      .cons (by decide : squareWithLeaves.Adj 1 5) .nil, ?_⟩
  unfold Walk.IsHamiltonian
  decide

/-! ### A complete graph with two leaves at one vertex -/

/-- The complete graph on `0, 1, 2, 3` with the leaves `4` and `5` at `0`. -/
abbrev completeWithTwoLeaves : SimpleGraph (Fin 6) :=
  fromEdgeSet ↑({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3), s(0, 4), s(0, 5)} :
    Finset (Sym2 (Fin 6)))

theorem completeWithTwoLeaves_isPhylogeneticNetwork :
    IsPhylogeneticNetwork completeWithTwoLeaves {4, 5} := by
  refine ⟨inferInstance, ⟨4, by simp⟩, by decide, fun v => ?_, fun v => ?_⟩
  · rw [encard_neighborSet]
    exact_mod_cast (by decide : ∀ v, completeWithTwoLeaves.degree v ≠ 2) v
  · rw [encard_neighborSet, Nat.cast_eq_one]
    simpa using (by decide : ∀ v : Fin 6, completeWithTwoLeaves.degree v = 1 ↔ v = 4 ∨ v = 5) v

theorem completeWithTwoLeaves_not_exists_isHamiltonian :
    ¬ ∃ p : completeWithTwoLeaves.Walk 4 5, p.IsHamiltonian := by
  rintro ⟨p, hp⟩
  have hlen : p.length = 5 := by
    have := hp.length_eq
    simpa using this
  have hnil : ¬ p.Nil := by
    rw [← Walk.length_eq_zero_iff]
    omega
  -- both leaves hang at `0`, which a path visits once
  have hsnd : p.getVert 1 = 0 :=
    (by decide : ∀ w : Fin 6, completeWithTwoLeaves.Adj 4 w → w = 0) _ (p.adj_snd hnil)
  have hpen : p.getVert 4 = 0 := by
    have := (by decide : ∀ w : Fin 6, completeWithTwoLeaves.Adj w 5 → w = 0) _
      (p.adj_penultimate hnil)
    rwa [Walk.penultimate, hlen] at this
  have := hp.isPath.getVert_injOn (by simp [hlen] : 1 ∈ {i | i ≤ p.length})
    (by simp [hlen] : 4 ∈ {i | i ≤ p.length}) (hsnd.trans hpen.symm)
  omega

theorem completeWithTwoLeaves_not_looselyTreeBased :
    ¬ LooselyTreeBased completeWithTwoLeaves {4, 5} :=
  mt (looselyTreeBased_pair_iff_exists_isHamiltonian (by decide)).mp
    completeWithTwoLeaves_not_exists_isHamiltonian

/-! ### A binary network -/

/-- The triangle `0 1 2` with the leaves `3`, `4`, `5` at `0`, `1`, `2`. -/
abbrev binaryTriangle : SimpleGraph (Fin 6) :=
  fromEdgeSet ↑({s(0, 1), s(1, 2), s(0, 2), s(0, 3), s(1, 4), s(2, 5)} : Finset (Sym2 (Fin 6)))

/-- The triangle `binaryTriangle` without the edge `0 1`. -/
abbrev binaryTriangleTree : SimpleGraph (Fin 6) :=
  fromEdgeSet ↑({s(1, 2), s(0, 2), s(0, 3), s(1, 4), s(2, 5)} : Finset (Sym2 (Fin 6)))

theorem binaryTriangle_looselyTreeBased : LooselyTreeBased binaryTriangle {v | 3 ≤ v.val} := by
  have hle : ∀ u v, binaryTriangleTree.Adj u v → binaryTriangle.Adj u v := by decide
  refine ⟨binaryTriangleTree, fun u v h => hle u v h,
    isTree_iff_connected_and_card.mpr ⟨by decide, ?_⟩, fun v => ?_⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
    simp only [edgeFinset, edgeSet_fromEdgeSet, Fin.isValue, Finset.coe_insert,
      Finset.coe_singleton, Set.toFinset_sdiff, Set.toFinset_insert, Set.toFinset_singleton,
      Fintype.card_fin, Nat.reduceEqDiff]
    decide
  · rw [encard_neighborSet, Nat.cast_eq_one]
    exact (by decide : ∀ v : Fin 6, binaryTriangleTree.degree v = 1 ↔ 3 ≤ v.val) v

theorem binaryTriangle_strictlyTreeBased : StrictlyTreeBased binaryTriangle {v | 3 ≤ v.val} := by
  have h := treeBased_iff_of_encard_le_three (N := binaryTriangle) (X := {v | 3 ≤ v.val})
    (fun v => by
      rw [encard_neighborSet]
      exact_mod_cast (by decide : ∀ v, binaryTriangle.degree v ≠ 2) v)
    (fun v => by
      rw [encard_neighborSet]
      exact_mod_cast (by decide : ∀ v, binaryTriangle.degree v ≤ 3) v)
  exact h.2.mp (h.1.mp binaryTriangle_looselyTreeBased)

end DomainsTest.Biology.Phylogenetics.UnrootedTreeBasedNetworks
