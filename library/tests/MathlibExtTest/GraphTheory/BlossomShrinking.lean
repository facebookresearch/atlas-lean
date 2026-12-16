/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.GraphTheory.BlossomShrinking
import MathlibExt.Combinatorics.Matching.GallaiEdmonds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

open SimpleGraph MetaMathlibExt MathlibExt.Combinatorics.Matching

namespace BlossomShrinkingTest

-- On the triangle with base 0, matched cycle edge 1--2 and matched stem edge 0--3, the
-- first cycle neighbour in the outside row of the unmatched incident edge determines the
-- even arc; that edge may be entering or leaving.
private def expand (w : List (Option Nat)) (attachment : Nat := 2) :=
  expandBlossomVertices 0 id [0, 1, 2, 0] (fun _ ↦ [7, attachment]) (fun i ↦ i < 3) w

example : expand [some 4, some 3, none, some 5] = [4, 3, 0, 1, 2, 5] := by decide

example : expand [some 5, none, some 3, some 4] = [5, 2, 1, 0, 3, 4] := by decide

-- Free contraction endpoint, opposite-side attachment, attachment at the base, and avoidance.
example : expand [none, some 5] 1 = [0, 2, 1, 5] ∧ expand [some 5, none] 0 = [5, 0] ∧
    expand [some 4, some 3] = [4, 3] := by decide

private abbrev V := Fin 5
private abbrev G := (⊤ : SimpleGraph V)
private abbrev U := G.subgraphOfAdj (by decide : G.Adj 1 2)
private abbrev W := G.subgraphOfAdj (by decide : G.Adj 0 3)
private abbrev M := U ⊔ W
private def B : G.Walk 1 1 := .cons (by decide : G.Adj 1 2)
  (.cons (by decide : G.Adj 2 0) (.cons (by decide : G.Adj 0 1) .nil))
private def P : G.Walk 4 0 := .cons (by decide : G.Adj 4 3) (.cons (by decide : G.Adj 3 0) .nil)

private theorem hm : M.IsMatching := by
  apply (Subgraph.IsMatching.subgraphOfAdj _).sup (Subgraph.IsMatching.subgraphOfAdj _)
  rw [support_subgraphOfAdj, support_subgraphOfAdj, Set.disjoint_left]; decide

private theorem edges : M.edgeSet = {s(1, 2), s(0, 3)} := by
  rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, edgeSet_subgraphOfAdj]; ext; simp [or_comm]

private theorem hB : IsMatchingBlossom M B := by
  have inCycle : M.edgeSet ∩ B.edgeSet = {s(1, 2)} := by rw [edges]; ext; simp [B]; grind
  exact ⟨Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simp [B, Walk.cons_isPath_iff], by decide⟩,
    by rw [inCycle, Set.ncard_singleton]; rfl⟩

private theorem base : IsBlossomBase M B 0 := by
  refine ⟨by simp [B], ?_⟩; rintro ⟨v, hv, edge⟩
  change s(0, v) ∈ M.edgeSet at hv; rw [edges] at hv
  have inside := B.mem_verts_toSubgraph.mp edge.snd_mem
  fin_cases v <;> simp_all [B]

private theorem flower : IsMatchingFlower M B P := by
  refine ⟨hB, base, by simp [M, U, W, subgraphOfAdj_verts], by simp [P, Walk.cons_isPath_iff],
    ⟨1, rfl⟩, ?_, ?_⟩
  · intro i hi; change i < 2 at hi
    interval_cases i <;> change (s(_, _) ∈ M.edgeSet ↔ _) <;> rw [edges] <;> decide
  · ext; simp [B, P]; grind

-- A nontrivial flower, with a base that is not free: the matching on five vertices has two
-- edges; after shrinking, one retained edge is maximum. Exercise both directions of the iff.
example : IsMaximumMatching _ (blossomContraction M B) ∧ IsMaximumMatching G M := by
  have iff := maximumMatching_iff_blossomContraction hm B P flower
  have orig : IsMaximumMatching G M := by
    refine ⟨hm, fun K hK ↦ ?_⟩
    have cnt := GallaiEdmonds.matching_verts_ncard_eq G hK
    have bound := Set.ncard_le_ncard (Set.subset_univ K.verts)
    rw [Set.ncard_univ, Nat.card_fin] at bound
    rw [edges, Set.ncard_pair (by decide)]; omega
  have shrink := iff.mp orig
  exact ⟨shrink, iff.mpr shrink⟩

-- Its retained matching edge is exactly the stem's last edge, not a free choice of attachment.
example (x : ↥(B.toSubgraph.vertsᶜ : Set V)) :
    (blossomContraction M B).Adj (some x) none ↔ (x : V) = 3 := by
  exact (blossomContraction_adj_stem hm B P flower x).trans (by simp [P, Walk.penultimate])

-- Deleting the external matching edge exposes the base. Start at the contracted vertex and
-- target 4. The certified routine takes the actual ambient neighbor list of that target.
private abbrev d4 : ↥(B.toSubgraph.vertsᶜ : Set V) := ⟨4, by simp [B]⟩
private abbrev uMatched := Subgraph.IsMatching.subgraphOfAdj (by decide : G.Adj 1 2)
private theorem uBlossom : IsMatchingBlossom U B := by
  refine ⟨hB.1, ?_⟩
  have he : U.edgeSet ∩ B.edgeSet = U.edgeSet := by
    apply Set.inter_eq_self_of_subset_left; rw [edgeSet_subgraphOfAdj]; simp [B]
  rw [he, edgeSet_subgraphOfAdj, Set.ncard_singleton]; rfl
private theorem uBase : IsBlossomBase U B 0 :=
  ⟨base.1, fun ⟨z, hz, _⟩ ↦ (by rw [subgraphOfAdj_verts]; decide : (0 : V) ∉ U.verts) hz.fst_mem⟩

-- In the trivial-stem case the contracted graph is not maximum either. The original one-edge
-- matching is beaten by the two-edge matching above.
example : ¬IsMaximumMatching _ (blossomContraction U B) := by
  have fr : (0 : V) ∉ U.verts := by rw [subgraphOfAdj_verts]; decide
  have fl : IsMatchingFlower U B (.nil (u := 0)) :=
    ⟨uBlossom, uBase, fr, Walk.IsPath.nil, ⟨0, rfl⟩, by simp, by ext; simp [B]⟩
  intro contracted
  have max := (maximumMatching_iff_blossomContraction uMatched B _ fl).mpr contracted
  have bound := max.le_ncard hm
  rw [edges, edgeSet_subgraphOfAdj, Set.ncard_pair (by decide), Set.ncard_singleton] at bound
  omega

example : ∃ q : G.Walk 0 4, IsAugmentingWalk {s(1, 2)} q ∧ q.length ≤ 4 := by
  classical
  let H := G.contractOutside B.toSubgraph.vertsᶜ
  let K := blossomContraction U B
  have cnt := blossomContraction_edge_count U uMatched uBlossom
  rw [edgeSet_subgraphOfAdj, Set.ncard_singleton] at cnt
  change K.edgeSet.ncard + 1 = 1 at cnt
  have empty : K.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
  let e : H.Adj none (some d4) := ((contractOutside_adj_none G B.toSubgraph.vertsᶜ d4).mpr
    ⟨1, by simp [B], (by decide : G.Adj d4 1)⟩).symm
  have aug : IsAugmentingWalk K.edgeSet.toFinset e.toWalk := by
    rw [empty]; refine ⟨by simp, (Path.singleton e).prop.support_nodup, by simp, by simp,
      by simp, by simp⟩
  let row := fun x : ↥(B.toSubgraph.vertsᶜ : Set V) ↦ (G.neighborFinset x.val).toList
  have cert := blossomExpansion_correct uMatched B uBlossom uBase row
    (fun y ↦ decide (y ∈ B.toSubgraph.verts)) (by simp [row, ne_comm]) (by simp) e.toWalk aug
  obtain ⟨q, hq, len, _, _⟩ := cert
  rw [edgeSet_subgraphOfAdj] at hq
  exact ⟨q, by simpa using hq, len⟩

end BlossomShrinkingTest
