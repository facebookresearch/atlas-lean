/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Matching.VertexGeography
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases

open SimpleGraph Finset MathlibExt.Combinatorics.Matching
open MathlibExt.Combinatorics.Matching.GallaiEdmonds MetaMathlibExt.SpragueGrundy

private abbrev P := pathGraph 4
private abbrev K := (⊤ : SimpleGraph (Fin 3))
private abbrev S := starGraph (0 : Fin 4)

-- The path 0-1-2-3 has a perfect matching. At 1 both moves are legal, but
-- only the move to 0 wins. Being a neighbor of a winning vertex is insufficient.
private lemma pathPerfect : ∃ M : P.Subgraph, M.IsPerfectMatching := by
  let H := fromRel (fun i j : Fin 4 => (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3))
  have le : H ≤ P := by intro i j; revert i j; decide +kernel
  refine ⟨P.toSubgraph H le, Subgraph.isPerfectMatching_iff.mpr ?_⟩
  change ∀ i : Fin 4, ∃! j, H.Adj i j
  intro i; fin_cases i
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩

example : let g := vertexGeography P 1
    ¬IsP g (P, 1) ∧
    ((afterPair P 1 1, 0) ∈ g.moves (P, 1) ∧ IsP g (afterPair P 1 1, 0)) ∧
    ((afterPair P 1 1, 2) ∈ g.moves (P, 1) ∧ ¬IsP g (afterPair P 1 1, 2)) := by
  have win := (vertexGeography_all_winning_iff_perfect P).mpr pathPerfect
  have a := vertexGeography_winning_move_iff P 1 P (by decide : P.Adj 1 0)
  have b := vertexGeography_winning_move_iff P 1 P (by decide : P.Adj 1 2)
  have leaf := exists_maximumMatching_with_leaf (by decide : P.Adj 0 1)
    (by decide +kernel : ∀ x : Fin 4, P.Adj 0 x → x = 1)
  obtain ⟨M, hm, m01⟩ := leaf
  refine ⟨win 1, ⟨a.1, a.2.1.mpr ⟨win 1, M, hm, m01.symm⟩⟩, b.1, fun lose => ?_⟩
  obtain ⟨_, N, hN, n12⟩ := b.2.1.mp lose
  have must : 0 ∈ N.verts := by
    by_contra miss; exact win 0 ((vertexGeography_losing_iff P 0 P 0).mpr ⟨N, hN, miss⟩)
  obtain ⟨x, hx, _⟩ := hN.1 must
  obtain rfl : x = 1 := (by decide : ∀ x : Fin 4, P.Adj 0 x → x = 1) _ hx.adj_sub
  exact (by decide : (0 : Fin 4) ≠ 2) (hN.1.eq_of_adj_left hx.symm n12)

-- In K₁, ₃ every edge belongs to a maximum matching, but starting at a leaf
-- loses: its sole move leaves the opponent a win. The bipartite independent-set
-- test and the induced-vertex deletion equality both certify that loss.
private lemma star_leaf : IsP (vertexGeography S 1) (S, 1) := by
  apply (vertexGeography_bipartite_iff S 1 (IsBipartite.starGraph _) 1).mpr
  let leaves : Finset (Fin 4) := {1, 2, 3}
  have ind : S.IsIndepSet leaves := by decide +kernel
  intro t ht; have size := ht.maximum leaves ind
  exact (by decide +kernel : ∀ t : Finset (Fin 4), S.IsIndepSet t → leaves.card ≤ t.card → 1 ∈ t)
    t ht.isIndepSet size

example : (∃ M : S.Subgraph, IsMaximumMatching S M ∧ M.Adj 1 0) ∧
    IsP (vertexGeography S 1) (S, 1) ∧ ¬IsP (vertexGeography S 1) (afterPair S 1 1, 0) ∧
    matchingNum (S.induce ({1}ᶜ : Set (Fin 4))) = matchingNum S := by
  have e := exists_maximumMatching_with_leaf (by decide : S.Adj 1 0)
    (by decide +kernel : ∀ x : Fin 4, S.Adj 1 x → x = 0)
  have a := vertexGeography_winning_move_iff S 1 S (by decide : S.Adj 1 0)
  exact ⟨e, star_leaf, fun h => (a.2.1.mp h).1 star_leaf,
    (vertexGeography_deletion_test S 1 S 1).1.mp star_leaf⟩

-- The bipartiteness hypothesis matters: all starts lose on the triangle, but
-- a singleton maximum independent set can omit the start. Test a residual
-- triangle on its actual smaller vertex type via the factor-critical criterion.
private lemma triangleCritical : IsFactorCritical K := by
  intro v; let H := K.induce ({v}ᶜ : Set (Fin 3))
  refine ⟨⊤, Subgraph.isPerfectMatching_iff.mpr ?_⟩
  change ∀ x : {i : Fin 3 // i ∈ ({v}ᶜ : Set (Fin 3))}, ∃! y, H.Adj x y
  change ∀ x : {i : Fin 3 // i ∈ ({v}ᶜ : Set (Fin 3))},
    ∃! y : {i : Fin 3 // i ∈ ({v}ᶜ : Set (Fin 3))}, x.val ≠ y.val
  intro x
  have cert : ∀ v x : Fin 3, x ≠ v → ∃ y : Fin 3, y ≠ v ∧ x ≠ y ∧
      ∀ z : Fin 3, z ≠ v → x ≠ z → z = y := by decide +kernel
  obtain ⟨y, yv, xy, unique⟩ := cert v x.val x.prop
  exact ⟨⟨y, yv⟩, xy, fun z xz => Subtype.ext (unique z.val z.prop xz)⟩

example : (∀ v : Fin 3, IsP (vertexGeography K v) (K, v)) ∧
    ∃ t : Finset (Fin 3), K.IsMaximumIndepSet t ∧ (0 : Fin 3) ∉ t := by
  refine ⟨(vertexGeography_all_losing_iff_factorCritical K connected_top).mpr triangleCritical,
    {1}, ⟨by decide, ?_⟩, by decide⟩
  decide +kernel

-- Dropping connectedness from the factor-critical equivalence would be false:
-- with two isolated vertices every start is terminal, yet the graph has even order.
example : (∀ v : Fin 2, IsP (vertexGeography ⊥ v) ((⊥ : SimpleGraph (Fin 2)),v)) ∧
    ¬ IsFactorCritical (⊥ : SimpleGraph (Fin 2)) := by
  constructor
  · intro v; apply (isP_iff (vertexGeography ⊥ v) ((⊥ : SimpleGraph (Fin 2)),v)).mpr
    rintro ⟨J,w⟩ h; exact False.elim ((vertexGeography_move_iff _ v _ J v w).mp h).2
  · intro h; have odd := h.odd_card
    exact (by decide : ¬Odd 2) (by simpa [Nat.card_eq_fintype_card] using odd)
