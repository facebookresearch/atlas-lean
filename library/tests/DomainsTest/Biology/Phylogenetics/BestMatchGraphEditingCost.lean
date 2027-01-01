/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.Phylogenetics.BestMatchGraphEditingCost

/-!
# Tests for the memory layout of best match graph editing instances

These examples check `Domains.Biology.Phylogenetics.BestMatchGraphEditingCost` on an instance with
three vertices, two colours and the partition into the blocks `{0, 1}` and `{2}`: it is properly
coloured, its partition has two blocks, and the memory `Cost.input` holds the number of vertices,
a colour, the block labels of two vertices, an arc, a pair that is not an arc and the first word
after the layout. They also check the boundary cases: with no vertex every word of the memory holds
`0`, and a partition of at most one vertex has at most one block.
-/

namespace DomainsTest.Biology.Phylogenetics.BestMatchGraphEditingCost

open Domains.Biology.Phylogenetics.BestMatchGraphEditing

/-! ### An instance with three vertices -/

private def threeGraph : Digraph (Fin 3) where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)

private def threeColour (v : Fin 3) : ℕ := min v.val 1

private def threeBlock (v : Fin 3) : ℕ := v.val / 2

private def threeSetoid : Setoid (Fin 3) where
  r a b := threeBlock a = threeBlock b
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

private instance : DecidableRel threeSetoid.r := fun a b =>
  inferInstanceAs (Decidable (threeBlock a = threeBlock b))

private def threePartition : Finpartition (Finset.univ : Finset (Fin 3)) :=
  Finpartition.ofSetoid threeSetoid

private theorem threePartition_parts : threePartition.parts = {{0, 1}, {2}} := by
  rw [threePartition, Finpartition.ofSetoid, Finpartition.ofSetSetoid_parts]
  decide

-- The instance satisfies the hypotheses of the running-time statement: it is properly coloured
-- and its partition has two blocks.
example : ∀ x y, threeGraph.Adj x y → threeColour x ≠ threeColour y := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [threeGraph, threeColour]

example : threePartition.parts.card = 2 := by
  rw [threePartition_parts]
  decide

-- Word `0` holds the number of vertices, `3`, and word `1 + 2` the colour of vertex `2`.
example : Cost.input threeGraph threeColour threePartition 0 = 3 := by
  simp [Cost.input]

example : Cost.input threeGraph threeColour threePartition 3 = 1 := by
  simp [Cost.input, threeColour]

-- Word `1 + 3 + 1` holds `0`, the least vertex of the block `{0, 1}` of vertex `1`, and word
-- `1 + 3 + 2` holds `2`, the least vertex of the block `{2}`.
example : Cost.input threeGraph threeColour threePartition 5 = 0 := by
  have h : threePartition.part 1 = {0, 1} :=
    threePartition.part_eq_of_mem (by rw [threePartition_parts]; decide) (by decide)
  simp [Cost.input, h]

example : Cost.input threeGraph threeColour threePartition 6 = 2 := by
  have h : threePartition.part 2 = {2} :=
    threePartition.part_eq_of_mem (by rw [threePartition_parts]; decide) (by decide)
  simp [Cost.input, h]

-- Word `1 + 2 · 3 + 3 · 0 + 1` holds `1`, since `(0, 1)` is an arc, and word `1 + 2 · 3 + 3 · 2`
-- holds `0`, since `(2, 0)` is not an arc.
example : Cost.input threeGraph threeColour threePartition 8 = 1 := by
  simp [Cost.input, threeGraph]

example : Cost.input threeGraph threeColour threePartition 13 = 0 := by
  simp [Cost.input, threeGraph]

-- The first word after the layout, word `1 + 2 · 3 + 3 · 3`, holds `0`.
example : Cost.input threeGraph threeColour threePartition 16 = 0 := by
  simp [Cost.input]

/-! ### Boundary cases -/

-- With no vertex, every word of the memory holds `0`.
example (G : Digraph (Fin 0)) (σ : Fin 0 → ℕ) (P : Finpartition (Finset.univ : Finset (Fin 0)))
    (w : ℕ) : Cost.input G σ P w = 0 := by
  unfold Cost.input
  split_ifs <;> first | omega | simp

-- A partition of at most one vertex has at most one block, so the running-time statement says
-- nothing about instances with fewer than two vertices.
example (n : ℕ) (hn : n ≤ 1) (P : Finpartition (Finset.univ : Finset (Fin n))) :
    P.parts.card ≤ 1 :=
  P.card_parts_le_card.trans (by simpa using hn)

end DomainsTest.Biology.Phylogenetics.BestMatchGraphEditingCost
