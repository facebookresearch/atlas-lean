/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.UnorderedTreeAlignment.ChildSubsets
import Mathlib.Data.List.Sublists

/-! Independent enumerations and unequal-degree boundary cases for the trial bound. -/

namespace UnorderedTreeAlignment.Tests

-- Enumerate subsets as sublists of distinct child identifiers, not by ternary assignments.
private def directNested (d : ℕ) : ℕ :=
  let subsets := (List.range d).sublists
  (subsets.flatMap fun outer ↦
    subsets.filter fun inner ↦ inner.all (fun x ↦ outer.contains x)).length

example : directNested 0 = 1 ∧ directNested 3 = 27 ∧ directNested 4 = 81 := by decide
example : Fintype.card (Nested (Fin 2)) = directNested 2 := by decide
example : Fintype.card (Finset (Fin 3) × Finset (Fin 0)) = 8 := by decide

-- Enumerate the two directions separately. For degrees (1,4), the larger exponent belongs
-- to the term with just ONE possible distinguished opposite child, not four.
private def directTrials (a b : ℕ) : ℕ × ℕ :=
  let xs := (List.range a).sublists
  let ys := (List.range b).sublists
  -- Enumerate each outer subset and its own sublists. Each nested pair has one completion
  -- for every opposite subset and marked child; count these without concatenating copies.
  let dir (outer inner : List (List ℕ)) (opposite : List ℕ) :=
    outer.foldl (fun acc A ↦ acc + A.sublists.length * inner.length * opposite.length) 0
  (dir xs ys (List.range b), dir ys xs (List.range a))

example : directTrials 1 4 = (192, 162) ∧ directTrials 4 1 = (162, 192) := by decide
example : branches 1 4 = (directTrials 1 4).1 + (directTrials 1 4).2 := by decide
example : branches 1 3 > 2 * 3 ^ 3 * 2 ^ 1 ∧ branches 1 3 ≤ 3 * 3 ^ 3 * 2 ^ 1 := by decide
example : branches 0 0 = 0 ∧ branches 0 4 = 64 ∧ branches 4 0 = 64 := by decide

private def singleton : Shape 0 := fun i ↦ i.elim0
private def star : Shape 3 := fun _ ↦ 0
example : children singleton 0 = ∅ ∧ (children star 0).card = 3 ∧ children star 2 = ∅ := by decide

-- At the singleton root there is still the empty subset, but no distinguished child on its side.
example : Fintype.card (SplitTrial ↥(children singleton 0) ↥(children star 0)) = 24 := by
  rw [card_splitTrial, Fintype.card_coe, Fintype.card_coe]
  decide

end UnorderedTreeAlignment.Tests
