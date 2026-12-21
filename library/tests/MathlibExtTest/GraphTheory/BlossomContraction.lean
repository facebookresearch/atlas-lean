/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.BlossomContraction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

open SimpleGraph MathlibExt.Combinatorics.Matching

namespace BlossomContractionTest

private abbrev V := Fin 5
private abbrev G := (⊤ : SimpleGraph V)
private abbrev U := G.subgraphOfAdj (by decide : G.Adj 1 2)
private abbrev W := G.subgraphOfAdj (by decide : G.Adj 0 3)
private abbrev M := U ⊔ W

-- Start the triangle at 1, not at its base 0. The base is matched to the outside vertex 3.
private def B : G.Walk 1 1 := .cons (by decide : G.Adj 1 2)
  (.cons (by decide : G.Adj 2 0) (.cons (by decide : G.Adj 0 1) .nil))

private theorem matching : M.IsMatching := by
  apply (Subgraph.IsMatching.subgraphOfAdj _).sup (Subgraph.IsMatching.subgraphOfAdj _)
  rw [support_subgraphOfAdj, support_subgraphOfAdj, Set.disjoint_left]
  decide

private theorem matchingEdges : M.edgeSet = {s(1, 2), s(0, 3)} := by
  rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, edgeSet_subgraphOfAdj]
  ext; simp [or_comm]

private theorem blossom : IsMatchingBlossom M B := by
  have edge : M.edgeSet ∩ B.edgeSet = {s(1, 2)} := by
    rw [matchingEdges]; ext e
    simp [B]; grind
  refine ⟨Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by decide⟩, ?_⟩
  · simp [B, Walk.cons_isPath_iff]
  · rw [edge, Set.ncard_singleton]; rfl

private theorem base : IsBlossomBase M B 0 := by
  refine ⟨by simp [B], ?_⟩
  rintro ⟨z, hz, hc⟩
  change s(0, z) ∈ M.edgeSet at hz
  rw [matchingEdges] at hz
  have hh := hc.snd_mem
  rw [Walk.mem_verts_toSubgraph] at hh
  simp [B] at hh
  fin_cases z <;> simp_all

private theorem outside3 : (3 : V) ∉ B.toSubgraph.verts := by simp [B]

example : (blossomContraction M B).IsMatching ∧
    (blossomContraction M B).Adj (some ⟨3, outside3⟩) none ∧
    (blossomContraction M B).edgeSet.ncard = 1 := by
  obtain ⟨hm, _, hb⟩ := blossomContraction_isMatching M matching blossom base
  have count := blossomContraction_edge_count M matching blossom
  rw [matchingEdges, Set.ncard_pair (by decide)] at count
  refine ⟨hm, (hb _).mpr ?_, ?_⟩
  · change s(3, 0) ∈ M.edgeSet
    rw [matchingEdges]; decide
  · change (blossomContraction M B).edgeSet.ncard + 1 = 2 at count
    omega

-- The alternating stem 4--3--0 meets the blossom only at its tip. The length-zero walk at
-- that same tip is not a stem for this matching, since 0 is matched outside the triangle.
private def stem : G.Walk 4 0 := .cons (by decide : G.Adj 4 3) (.cons (by decide : G.Adj 3 0) .nil)

example : IsMatchingFlower M B stem ∧ ¬IsMatchingFlower M B (.nil (u := 0)) := by
  constructor
  · refine ⟨blossom, base, ?_, ?_, ⟨1, rfl⟩, ?_, ?_⟩
    · simp [M, U, W, subgraphOfAdj_verts]
    · simp [stem, Walk.cons_isPath_iff]
    · intro i hi
      change i < 2 at hi
      interval_cases i <;> change (s(_, _) ∈ M.edgeSet ↔ _) <;> rw [matchingEdges] <;> decide
    · ext x
      simp only [Set.mem_inter_iff, Walk.mem_verts_toSubgraph, Set.mem_singleton_iff]
      simp [B, stem]; grind
  · intro h
    exact h.2.2.1 (by simp [M, U, W, subgraphOfAdj_verts])

-- Removing the external matching edge leaves a genuine zero-length stem at the same base.
-- The contracted ambient graph still has outside neighbors, but its matching has no edges.
example : IsMatchingFlower U B (.nil (u := 0)) ∧ (blossomContraction U B).edgeSet.ncard = 0 := by
  have hU := Subgraph.IsMatching.subgraphOfAdj (by decide : G.Adj 1 2)
  have he : U.edgeSet ∩ B.edgeSet = U.edgeSet := by
    apply Set.inter_eq_self_of_subset_left
    rw [edgeSet_subgraphOfAdj]; simp [B]
  have hB : IsMatchingBlossom U B := by
    refine ⟨blossom.1, ?_⟩
    rw [he, edgeSet_subgraphOfAdj, Set.ncard_singleton]; rfl
  have free : (0 : V) ∉ U.verts := by rw [subgraphOfAdj_verts]; decide
  have hb : IsBlossomBase U B 0 := ⟨base.1, fun ⟨_, h, _⟩ ↦ free h.fst_mem⟩
  refine ⟨⟨hB, hb, free, Walk.IsPath.nil, ⟨0, rfl⟩, by simp, ?_⟩, ?_⟩
  · ext v; simp [B]
  · have count := blossomContraction_edge_count U hU hB
    rw [edgeSet_subgraphOfAdj, Set.ncard_singleton] at count
    change (blossomContraction U B).edgeSet.ncard + 1 = 1 at count
    omega

-- Distinct components can have distinct missed roots: an edgeless forest has only outer vertices.
example : let H := (⊥ : SimpleGraph Bool)
    let F : H.Subgraph := ⊤
    let N : H.Subgraph := ⊥
    IsMatchingForest N F ∧ ∀ x : F.verts, ¬HasForestParity N F x true := by
  intro H F N
  have edgeless : F.coe = ⊥ := by ext; rfl
  have same {x y : F.verts} (h : F.coe.Reachable x y) : x = y := by
    rwa [edgeless, reachable_bot] at h
  have forest : IsMatchingForest N F := by
    refine ⟨edgeless ▸ isAcyclic_bot, ?_, ?_, by rintro _ _ _ ⟨⟩⟩
    · intro x; exact ⟨x, ⟨.refl x, by simp [N]⟩, fun _ h ↦ same h.1⟩
    · intro r x _ p i hi
      have hz := Walk.length_eq_zero_iff.mpr (p.prop.nil_iff_eq.mpr (same p.val.reachable))
      omega
  refine ⟨forest, ?_⟩
  intro x h
  have outer : HasForestParity N F x false := ⟨x, Path.nil, by simp [N], rfl⟩
  exact Bool.noConfusion ((existsUnique_forestParity N forest x).unique outer h)

end BlossomContractionTest
