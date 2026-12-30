/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.Binets

/-! Tests of the binet codes, typed splits and subnet display. -/

namespace DomainsTest.Biology.Phylogenetics.Binets

open Domains.Biology.Phylogenetics.Binets

-- Reticulation orientation matters, but exchanging the two tree labels gives no new tree.
example : shape (0, 1, true) = {(2, 3), (2, 4), (3, 0), (3, 4), (4, 1)} ∧
    shape (1, 0, true) ≠ shape (0, 1, true) ∧
    shape (1, 0, false) = shape (0, 1, false) := by decide

example : ¬ Valid {(1, 0, false)} := by simp [Valid]

example : ¬ Thin {(0, 1, true), (1, 0, true)} := by
  intro h
  have he := h (x₁ := (0, 1, true)) (x₂ := (1, 0, true)) (by decide) (by decide) (by decide)
  contradiction

-- The tree gives two arcs within the right side. Only one direction crosses the split.
private def sample : Finset Binet := {(0, 1, true), (1, 2, false)}

example : Arc sample 2 1 ∧ Arc sample 1 2 ∧ Arc sample 0 1 ∧ ¬ Arc sample 1 0 := by
  unfold Arc
  decide

example : TypedSplit sample {0} {1, 2} := by
  refine ⟨⟨{0}, {1, 2}, by decide, by decide, by decide, by decide, rfl⟩, .inr (.inl ?_)⟩
  simp [Arc, sample]

example : restrict sample {1, 2} = {(1, 2, false)} ∧ restrict sample {0} = ∅ := by decide

-- In a directed triangle neither side is a sink and the crossing arcs are asymmetric.
example : ¬ TypedSplit {(0, 1, true), (1, 2, true), (2, 0, true)} {0} {1, 2} := by
  rintro ⟨_, h | h | h⟩
  · exact h 0 (by decide) 1 (by decide) (by unfold Arc; decide)
  · exact h 0 (by decide) 2 (by decide) (by unfold Arc; decide)
  · have eq := h 0 (by decide) 1 (by decide)
    exact (by unfold Arc; decide : ¬ Arc {(0, 1, true), (1, 2, true), (2, 0, true)} 1 0)
      (eq.mp (by unfold Arc; decide))

private def tree : Arcs := shape (0, 1, false)

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Digraph.SecondNeighborhood (outDegree outNeighborhood)

-- A level-1 witness: the star has no reticulations. Its only non-leaf is its root.
example : LevelOneOn {0, 1} tree ∧ Displays tree tree := by
  let r : vertices tree := ⟨2, by decide⟩
  have ht : taxa tree = {0, 1} := by decide
  have hlsa : IsLSA tree r (taxa tree) r := by
    refine ⟨⟨by decide, fun _ _ _ hp => List.mem_of_mem_head? hp.2.1⟩, ?_⟩
    intro u hu
    have hmem := u.property
    have hn := hu.1
    simp [vertices, taxa, tree, shape] at hmem hn
    have he : u = r := Subtype.ext (by change u.val = 2; omega)
    rw [he]
  constructor
  · refine ⟨⟨ht, r, ⟨?_, ?_, ?_, ?_, ?_⟩, ht ▸ hlsa⟩, ?_⟩
    · intro v hv
      obtain ⟨a, ha, _⟩ := Relation.TransGen.head'_iff.mp hv
      obtain ⟨b, _, hb⟩ := Relation.TransGen.tail'_iff.mp hv
      simp [graph, tree, shape] at ha hb
      omega
    · intro v
      by_cases h : v = r
      · rw [h]
      · exact .single ((by decide : ∀ u : vertices tree, u ≠ r → (graph tree).Adj r u) v h)
    · rw [inDegree, Nat.card_eq_fintype_card]
      decide
    · rw [outDegree, outNeighborhood, Set.ncard_ofPred, Nat.card_eq_fintype_card]
      decide
    · simp only [inDegree, outDegree, outNeighborhood, Set.ncard_ofPred, Nat.card_eq_fintype_card]
      decide
    · have hnone : ∀ v, ¬ IsReticulation (graph tree) v := by
        simp only [IsReticulation, inDegree, Nat.card_eq_fintype_card]
        decide
      exact fun _ _ _ hv => (hnone _ hv.2).elim
  -- Restricting to both leaves keeps both arcs and requires no splicing.
  have keep : pathArcs tree r.val (taxa tree) = tree := by
    classical
    apply Finset.filter_true_of_mem
    intro e he
    simp [tree, shape] at he
    rcases he with rfl | rfl
    · exact ⟨.refl, 0, by decide, .refl⟩
    · exact ⟨.refl, 1, by decide, .refl⟩
  refine ⟨Finset.Subset.refl _, r, r, ?_, hlsa, tree, ?_, by decide,
    rfl, RelIso.refl _, fun _ _ => rfl⟩
  · exact Digraph.mem_roots.mpr fun u => by simp [graph, r, tree, shape]
  · rw [keep]

end DomainsTest.Biology.Phylogenetics.Binets
