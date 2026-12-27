/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ArithmeticalStructureCoconutCount

/-!
# Checks for the coconut tree counting formula

The examples exercise the ballot weights and the terms from deleting all or all but one leaf.
-/

namespace MetaMathlibExt.ncard_arithmeticalStructure_coconutTree

example : ballotNumber 3 2 = 5 := by decide

example : ballotNumber 3 4 = 0 := by decide

example : coconutCountTerm 1 0 = 1 := by simp [coconutCountTerm_zero]

example : coconutCountTerm 2 1 = 0 := by simp [coconutCountTerm]

example : coconutCountTerm 3 1 = 1 := by simp [coconutCountTerm, catalan_two]

-- A one-vertex path with two leaves has one structure in which both leaves have label one.
example : Set.ncard {x : (Fin 1 ⊕ Fin 2 → ℕ) × (Fin 1 ⊕ Fin 2 → ℕ) |
    IsArithmeticalStructure (coconutTree 1 2) x.1 x.2} =
    Set.ncard {x : (Fin 1 ⊕ Fin 2 → ℕ) × (Fin 1 ⊕ Fin 2 → ℕ) |
      IsSmoothCoconut 1 2 x.1 x.2} + 1 := by
  rw [ncard_arithmeticalStructure_coconutTree (by decide) (by decide)]
  simp [Finset.sum_range_succ, coconutCountTerm, ballotNumber]

-- For a two-vertex path, both lengths of smooth source contribute with weight one.
example : Set.ncard {x : (Fin 2 ⊕ Fin 2 → ℕ) × (Fin 2 ⊕ Fin 2 → ℕ) |
    IsArithmeticalStructure (coconutTree 2 2) x.1 x.2} =
    (∑ p ∈ ({1, 2} : Finset ℕ),
      Set.ncard {x : (Fin p ⊕ Fin 2 → ℕ) × (Fin p ⊕ Fin 2 → ℕ) |
        IsSmoothCoconut p 2 x.1 x.2}) + 3 := by
  rw [ncard_arithmeticalStructure_coconutTree (by decide) (by decide)]
  have hIcc : Finset.Icc 3 4 = ({3, 4} : Finset ℕ) := by decide
  simp [Finset.sum_range_succ, coconutCountTerm, ballotNumber, catalan_two, hIcc]

-- The single edge has no structures whose designated leaf has label d ≠ 1.
example : Set.ncard {x : (Fin 1 ⊕ Fin 1 → ℕ) × (Fin 1 ⊕ Fin 1 → ℕ) |
    IsArithmeticalStructure (coconutTree 1 1) x.1 x.2 ∧ x.1 (.inr 0) ≠ 1} = 0 := by
  rw [ncard_arithmeticalStructure_coconutTree_one_leaf_ne_one (by decide)]
  simp

-- The three-vertex path has exactly one such structure.
example : Set.ncard {x : (Fin 2 ⊕ Fin 1 → ℕ) × (Fin 2 ⊕ Fin 1 → ℕ) |
    IsArithmeticalStructure (coconutTree 2 1) x.1 x.2 ∧ x.1 (.inr 0) ≠ 1} = 1 := by
  rw [ncard_arithmeticalStructure_coconutTree_one_leaf_ne_one (by decide)]
  simp [catalan_two]

-- With no extra path vertices the only descendant is the original structure.
example {p s : ℕ} (hp : 1 ≤ p) (hs : 2 ≤ s)
    {y : (Fin p ⊕ Fin s → ℕ) × (Fin p ⊕ Fin s → ℕ)} (hy : IsSmoothCoconut p s y.1 y.2) :
    Set.ncard {x : (Fin p ⊕ Fin s → ℕ) × (Fin p ⊕ Fin s → ℕ) |
      IsArithmeticalStructure (coconutTree p s) x.1 x.2 ∧ CoconutAncestor p s x p s y} = 1 := by
  rw [ncard_coconutDescendants hs hp le_rfl hy, Nat.sub_self, ballotNumber_zero_right]

-- With a single path vertex in the source and just two leaves we get the diagonal ballot number.
example {y : (Fin 1 ⊕ Fin 2 → ℕ) × (Fin 1 ⊕ Fin 2 → ℕ)} (hy : IsSmoothCoconut 1 2 y.1 y.2) :
    Set.ncard {x : (Fin 4 ⊕ Fin 2 → ℕ) × (Fin 4 ⊕ Fin 2 → ℕ) |
      IsArithmeticalStructure (coconutTree 4 2) x.1 x.2 ∧ CoconutAncestor 4 2 x 1 2 y} = 5 := by
  rw [ncard_coconutDescendants le_rfl le_rfl (by decide) hy]
  decide

-- Two insertions into a three-vertex path give nine distinct structures.
example {y : (Fin 3 ⊕ Fin 2 → ℕ) × (Fin 3 ⊕ Fin 2 → ℕ)} (hy : IsSmoothCoconut 3 2 y.1 y.2) :
    Set.ncard {x : (Fin 5 ⊕ Fin 2 → ℕ) × (Fin 5 ⊕ Fin 2 → ℕ) |
      IsArithmeticalStructure (coconutTree 5 2) x.1 x.2 ∧ CoconutAncestor 5 2 x 3 2 y} = 9 := by
  rw [ncard_coconutDescendants le_rfl (by decide) (by decide) hy]
  decide

end MetaMathlibExt.ncard_arithmeticalStructure_coconutTree
