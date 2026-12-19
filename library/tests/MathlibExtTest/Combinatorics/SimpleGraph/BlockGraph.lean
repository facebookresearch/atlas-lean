/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.BlockGraph

open SimpleGraph

-- An isolated singleton is a block, not a cut vertex.
example : (⊥ : SimpleGraph Unit).IsBlockSet Set.univ ∧ ¬ (⊥ : SimpleGraph Unit).IsCutVertex () := by
  constructor
  · exact ⟨⟨Set.univ_nonempty, fun _ _ => Preconnected.of_subsingleton⟩, fun _ _ _ =>
      Set.subset_univ _⟩
  · rintro ⟨x, _, _, _⟩
    exact x.property (Subsingleton.elim _ _)

-- Both ends of the two-vertex path lie in its single, bridge block.
example : (pathGraph 2).IsBlockSet Set.univ := by
  have e : (pathGraph 2).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  obtain ⟨B, ⟨hB, hx, hy⟩, _⟩ := e.existsUnique_blockSet
  have he : B = Set.univ := Set.eq_univ_of_forall fun v => by
    rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> assumption
  exact he ▸ hB

-- On the three-vertex path deleting the middle vertex isolates its two neighbours.
private lemma middleCut : (pathGraph 3).IsCutVertex 1 := by
  let s : Set (Fin 3) := {1}ᶜ
  have hempty : (pathGraph 3).induce s = ⊥ := by
    ext x y
    simp only [induce_adj, pathGraph_adj, bot_adj, iff_false]
    have hx : x.val ≠ 1 := x.property
    have hy : y.val ≠ 1 := y.property
    omega
  let x : s := ⟨0, by decide⟩
  let y : s := ⟨2, by decide⟩
  refine ⟨x, y, preconnected_pathGraph 3 _ _, ?_⟩
  change ¬ ((pathGraph 3).induce s).Reachable x y
  rw [hempty, reachable_bot]
  exact fun h => (by decide : (0 : Fin 3) ≠ 2) (congrArg Subtype.val h)

example : ∃ B : {S // (pathGraph 3).IsBlockSet S},
    (pathGraph 3).blockCutGraph.Adj (.inl ⟨1, middleCut⟩) (.inr B) := by
  have e : (pathGraph 3).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  obtain ⟨B, ⟨hB, _, hv⟩, _⟩ := e.existsUnique_blockSet
  exact ⟨⟨B, hB⟩, hv⟩

example : (pathGraph 3).blockCutGraph.IsTree :=
  (connected_pathGraph_add_one 2).isTree_blockCutGraph
