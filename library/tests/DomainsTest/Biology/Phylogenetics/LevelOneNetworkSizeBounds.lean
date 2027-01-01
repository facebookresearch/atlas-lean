/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.LevelOneNetworkSizeBounds
import Mathlib.Tactic.FinCases

/-! Tests for binary level-1 networks on two examples. The simple network with three leaves is a
proper binary level-1 network with seven vertices and seven arcs; it is simple, has no non-trivial
cut arc, has `{4, 6}` among its softwired clusters and is consistent with the triplet `46|5`. The
binary tree with three leaves is a binary level-1 network without reticulation and with exactly
one non-trivial cut arc. -/

namespace DomainsTest.Biology.Phylogenetics.LevelOneNetworkSizeBounds

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Domains.Biology.Phylogenetics.LevelOneNetworkSizeBounds
open Digraph.SecondNeighborhood (outDegree)

/-- The simple level-1 network with three leaves: root `0`, tree vertices `1` and `2`,
reticulation `3` below both of them, and leaves `4`, `5`, `6` below `1`, `2`, `3`. -/
def triLeafGall : Digraph (Fin 7) where
  Adj a b := (a, b) ∈ [(0, 1), (0, 2), (1, 3), (2, 3), (1, 4), (2, 5), (3, 6)]

instance instDecidableRelTriLeafGallAdj : DecidableRel triLeafGall.Adj := fun a b =>
  inferInstanceAs (Decidable ((a, b) ∈ [(0, 1), (0, 2), (1, 3), (2, 3), (1, 4), (2, 5), (3, 6)]))

/-- The binary tree with three leaves: root `0`, tree vertex `1`, and leaves `2` below the root
and `3`, `4` below `1`. -/
def triLeafTree : Digraph (Fin 5) where
  Adj a b := (a, b) ∈ [(0, 1), (0, 2), (1, 3), (1, 4)]

instance instDecidableRelTriLeafTreeAdj : DecidableRel triLeafTree.Adj := fun a b =>
  inferInstanceAs (Decidable ((a, b) ∈ [(0, 1), (0, 2), (1, 3), (1, 4)]))

/-- If the underlying undirected graph of a digraph on `Fin m` has no triangle, then every cycle
in it has length at least four. -/
theorem four_le_length {m : ℕ} {G : Digraph (Fin m)}
    (h : ∀ x y z, G.toSimpleGraphInclusive.Adj x y → G.toSimpleGraphInclusive.Adj y z →
      G.toSimpleGraphInclusive.Adj z x → False)
    (v : Fin m) (c : G.toSimpleGraphInclusive.Walk v v) (hc : c.IsCycle) : 4 ≤ c.length := by
  have h3 := hc.three_le_length
  by_contra hlt
  have hlen : c.length = 3 := by omega
  match c, hlen with
  | .cons h₁ (.cons h₂ (.cons h₃ .nil)), _ => exact h _ _ _ h₁ h₂ h₃

theorem triLeafGall_isNetwork : IsNetwork triLeafGall 0 := by
  have hlt : ∀ u v : Fin 7, triLeafGall.Adj u v → u.val < v.val := by decide
  refine ⟨Digraph.IsTopologicalOrder.isAcyclic (σ := finCongr (Fintype.card_fin 7).symm)
    (fun u v huv => Fin.lt_def.mpr (hlt u v huv)), fun v => ?_, ?_, ?_, fun v hv => ?_⟩
  · have h01 : triLeafGall.Adj 0 1 := by decide
    have h02 : triLeafGall.Adj 0 2 := by decide
    have h13 : triLeafGall.Adj 1 3 := by decide
    fin_cases v
    · exact .refl
    · exact .single h01
    · exact .single h02
    · exact .tail (.single h01) h13
    · exact .tail (.single h01) (by decide)
    · exact .tail (.single h02) (by decide)
    · exact .tail (.tail (.single h01) h13) (by decide)
  · rw [inDegree_eq_card]
    decide
  · rw [outDegree_eq_card]
    decide
  · simp only [inDegree_eq_card, outDegree_eq_card]
    revert hv
    revert v
    decide

theorem triLeafTree_isNetwork : IsNetwork triLeafTree 0 := by
  have hlt : ∀ u v : Fin 5, triLeafTree.Adj u v → u.val < v.val := by decide
  refine ⟨Digraph.IsTopologicalOrder.isAcyclic (σ := finCongr (Fintype.card_fin 5).symm)
    (fun u v huv => Fin.lt_def.mpr (hlt u v huv)), fun v => ?_, ?_, ?_, fun v hv => ?_⟩
  · have h01 : triLeafTree.Adj 0 1 := by decide
    fin_cases v
    · exact .refl
    · exact .single h01
    · exact .single (by decide)
    · exact .tail (.single h01) (by decide)
    · exact .tail (.single h01) (by decide)
  · rw [inDegree_eq_card]
    decide
  · rw [outDegree_eq_card]
    decide
  · simp only [inDegree_eq_card, outDegree_eq_card]
    revert hv
    revert v
    decide

/-- The reticulations of the simple network: the vertex `3` only. -/
theorem triLeafGall_isReticulation_iff (v : Fin 7) : IsReticulation triLeafGall v ↔ v = 3 := by
  rw [IsReticulation, inDegree_eq_card]
  fin_cases v <;> decide

theorem triLeafGall_isLevelOneNetwork : IsLevelOneNetwork triLeafGall 0 := by
  refine ⟨triLeafGall_isNetwork, fun B _ => ?_, four_le_length (fun x y z hxy hyz hzx => ?_)⟩
  · calc {v | v ∈ B.verts ∧ IsReticulation triLeafGall v}.ncard ≤ ({3} : Set (Fin 7)).ncard :=
          Set.ncard_le_ncard (fun v hv => (triLeafGall_isReticulation_iff v).mp hv.2)
      _ = 1 := Set.ncard_singleton 3
  · rw [adj_iff] at hxy hyz hzx
    revert hxy hyz hzx
    revert x y z
    decide

theorem triLeafGall_isProper : IsProperLevelOneNetwork triLeafGall 0 := by
  refine ⟨triLeafGall_isLevelOneNetwork, fun h => ?_⟩
  obtain ⟨C, hC, h3⟩ :=
    exists_gall_of_isReticulation triLeafGall_isNetwork ((triLeafGall_isReticulation_iff 3).mpr rfl)
  have hpos := h C hC.1
  rw [Nat.le_zero, Set.ncard_eq_zero] at hpos
  have : (3 : Fin 7) ∈ {v | v ∈ C.verts ∧ IsReticulation triLeafGall v} :=
    ⟨h3, (triLeafGall_isReticulation_iff 3).mpr rfl⟩
  rw [hpos] at this
  exact this

theorem triLeafGall_leafCount : leafCount triLeafGall = 3 := by
  rw [leafCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [outDegree_eq_card]
  decide

/-- The simple network with three leaves has seven vertices and seven arcs and is simple. -/
theorem triLeafGall_bounds :
    Nat.card (Fin 7) = 7 ∧ Nat.card {a : Fin 7 × Fin 7 // triLeafGall.Adj a.1 a.2} = 7 ∧
      IsSimpleNetwork triLeafGall 0 :=
  -- The case `n = 3` of `card_vertices_and_arcs_bounds`.
  (card_vertices_and_arcs_bounds triLeafGall_isProper triLeafGall_leafCount).2.2.2.2.2 rfl

/-- The simple network with three leaves has no non-trivial cut arc. -/
theorem triLeafGall_nontrivialCutArcCount : nontrivialCutArcCount triLeafGall = 0 := by
  -- The network has one gall, so `gallCount_bound` gives `1 ≤ 3 - c - 2`.
  obtain ⟨-, C, hC, -⟩ := triLeafGall_bounds.2.2
  have hg : gallCount triLeafGall = 1 :=
    Nat.card_eq_one_iff_exists.mpr ⟨⟨C, (hC C).mpr rfl⟩, fun C' => Subtype.ext ((hC C'.1).mp C'.2)⟩
  have := (gallCount_bound triLeafGall_isLevelOneNetwork triLeafGall_leafCount).1
  rw [hg] at this
  omega

theorem triLeafTree_isLevelOneNetwork : IsLevelOneNetwork triLeafTree 0 := by
  refine ⟨triLeafTree_isNetwork, fun B _ => ?_, four_le_length (fun x y z hxy hyz hzx => ?_)⟩
  · have hempty : {v | v ∈ B.verts ∧ IsReticulation triLeafTree v} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _
      rw [IsReticulation, inDegree_eq_card]
      fin_cases v <;> decide
    rw [hempty, Set.ncard_empty]
    exact zero_le_one
  · rw [adj_iff] at hxy hyz hzx
    revert hxy hyz hzx
    revert x y z
    decide

theorem triLeafTree_leafCount : leafCount triLeafTree = 3 := by
  rw [leafCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [outDegree_eq_card]
  decide

theorem triLeafTree_reticulationCount : reticulationCount triLeafTree = 0 := by
  rw [reticulationCount, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨v, hv⟩ => ?_⟩
  rw [IsReticulation, inDegree_eq_card] at hv
  revert hv
  revert v
  decide

/-- The binary tree with three leaves has exactly one non-trivial cut arc. -/
theorem triLeafTree_nontrivialCutArcCount : nontrivialCutArcCount triLeafTree = 1 := by
  -- The tree has no reticulation, hence no gall, and the equality case of `gallCount_bound`
  -- gives `0 = 3 - c - 2`.
  have hb := (gallCount_bound triLeafTree_isLevelOneNetwork triLeafTree_leafCount).2
    (Or.inl triLeafTree_reticulationCount)
  have hg : gallCount triLeafTree = 0 := by
    rw [gallCount, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨C, hC⟩ => ?_⟩
    obtain ⟨v, hv, hr, -⟩ := hC.existsUnique_reticulation triLeafTree_isLevelOneNetwork
    have := triLeafTree_reticulationCount
    rw [reticulationCount, Nat.card_eq_zero] at this
    rcases this with h | h
    · exact h.false ⟨v, hr⟩
    · exact h.false
  rw [hg] at hb
  omega

/-- The simple network without the arc from `2` to `3`. -/
def triLeafGallLeft : Digraph (Fin 7) where
  Adj a b := (a, b) ∈ [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (3, 6)]

instance instDecidableRelTriLeafGallLeftAdj : DecidableRel triLeafGallLeft.Adj := fun a b =>
  inferInstanceAs (Decidable ((a, b) ∈ [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (3, 6)]))

/-- `{4, 6}` is a softwired cluster of the simple network with three leaves. -/
theorem triLeafGall_softwiredCluster :
    {x : Fin 7 | x = 4 ∨ x = 6} ∈ softwiredClusters triLeafGall := by
  -- Witness: the simple network without the arc from `2` to `3`, on all seven vertices, and the
  -- vertex `1`, below which the leaves `4` and `6` form a cherry.
  refine ⟨triLeafGallLeft, Set.univ, ⟨fun a b hab => ⟨?_, trivial, trivial⟩, fun x _ => trivial,
    0, trivial, ?_, ?_, fun w _ => ?_, fun w _ hw => ?_, fun w _ hw => ?_⟩, 1, trivial, ?_⟩
  · revert hab
    revert a b
    decide
  · rw [inDegree_eq_card]
    decide
  · rw [outDegree_eq_card]
    decide
  · have h01 : triLeafGallLeft.Adj 0 1 := by decide
    have h02 : triLeafGallLeft.Adj 0 2 := by decide
    have h13 : triLeafGallLeft.Adj 1 3 := by decide
    fin_cases w
    · exact .refl
    · exact .single h01
    · exact .single h02
    · exact .tail (.single h01) h13
    · exact .tail (.single h01) (by decide)
    · exact .tail (.single h02) (by decide)
    · exact .tail (.tail (.single h01) h13) (by decide)
  · rw [inDegree_eq_card]
    revert hw
    revert w
    decide
  · rw [outDegree_eq_card] at hw ⊢
    revert hw
    revert w
    decide
  · ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨by rw [outDegree_eq_card]; decide, .single (by decide)⟩
      · exact ⟨by rw [outDegree_eq_card]; decide,
          .tail (.single (show triLeafGallLeft.Adj 1 3 by decide)) (by decide)⟩
    · rintro ⟨hx, hreach⟩
      rw [outDegree_eq_card] at hx
      have hclosed : ∀ a b : Fin 7, (a = 1 ∨ a = 3 ∨ a = 4 ∨ a = 6) → triLeafGallLeft.Adj a b →
          b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 6 := by
        decide
      have hsub : ∀ y, Relation.ReflTransGen triLeafGallLeft.Adj 1 y → y = 1 ∨ y = 3 ∨ y = 4 ∨
          y = 6 := by
        intro y hy
        induction hy with
        | refl => exact Or.inl rfl
        | tail _ hbc ih => exact hclosed _ _ ih hbc
      rcases hsub x hreach with rfl | rfl | rfl | rfl
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- The triplet `46|5` is consistent with the simple network with three leaves. -/
theorem triLeafGall_isConsistentTriplet : IsConsistentTriplet triLeafGall 4 6 5 := by
  -- Witness: the paths `0, 2, 5` and `0, 1` from the root, and `1, 4` and `1, 3, 6` from `1`.
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, 0, 1, by decide,
    [0, 2, 5], [0, 1], [1, 4], [1, 3, 6], ?_⟩
  · rw [outDegree_eq_card]
    decide
  · rw [outDegree_eq_card]
    decide
  · rw [outDegree_eq_card]
    decide
  · simp only [Digraph.paths, Set.mem_ofPred_eq, List.Disjoint]
    decide

end DomainsTest.Biology.Phylogenetics.LevelOneNetworkSizeBounds
