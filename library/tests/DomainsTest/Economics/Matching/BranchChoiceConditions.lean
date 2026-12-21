/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Matching.BranchChoiceConditions
import Mathlib.Data.Fintype.Fin

/-!
# Tests for the conditions on branch choice functions

A choice function that always chooses nothing satisfies all five conditions, and one that
chooses the contract `0` from `{0, 1}` but not from `{0}` is not substitutable.
-/

namespace Domains.Economics.Matching.BranchChoiceConditions

open Finset

/-- The choice function that chooses no contract from any offered set. -/
def emptyChoice {Contract Branch : Type*} (X : Finset Contract) (branch : Contract → Branch)
    (b : Branch) : BranchChoiceFn X branch b :=
  ⟨fun _ => ∅, fun _ _ => empty_subset _, fun _ _ _ hx => absurd hx (notMem_empty _)⟩

section Empty

variable {Contract Agent Branch : Type*} [DecidableEq Contract] [DecidableEq Agent]
  (X : Finset Contract) (agent : Contract → Agent) (branch : Contract → Branch) (b : Branch)

example : IsSubstitutable (emptyChoice X branch b) := by
  intro _ _ _ _ _ _ _; simp [emptyChoice]

example : IsUnilaterallySubstitutable agent (emptyChoice X branch b) := by
  intro _ _ _ _ _ _ _ _; simp [emptyChoice]

example : IsBilaterallySubstitutable agent (emptyChoice X branch b) := by
  intro _ _ _ _ _ _ _ _ _; simp [emptyChoice]

example : SatisfiesLawOfAggregateDemand (emptyChoice X branch b) := by
  intro _ _ _ _ _; simp [emptyChoice]

example : SatisfiesIRC (emptyChoice X branch b) := by
  intro _ _ _ _ _; simp [emptyChoice]

end Empty

/-- On the contracts `0` and `1` of one branch, choose `0` exactly when `1` is also offered. -/
def chooseZeroWithOne : BranchChoiceFn (univ : Finset (Fin 2)) (fun _ => ()) () where
  choose Y := if (1 : Fin 2) ∈ Y then Y.filter (· = 0) else ∅
  choose_subset Y _ := by
    split_ifs
    · exact filter_subset _ _
    · exact empty_subset _
  choose_branch _ _ _ _ := rfl

/-- `0` is not chosen from `{0}` but is chosen from `{0, 1}`, so the choice is not
substitutable. -/
example : ¬ IsSubstitutable chooseZeroWithOne := by
  intro h
  exact h 0 (mem_univ _) 1 (mem_univ _) ∅ (empty_subset _) (by decide) (by decide)

end Domains.Economics.Matching.BranchChoiceConditions
