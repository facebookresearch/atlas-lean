/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ShortestCommonSupersequenceDefs

/-! Boundary cases for the binary shortest common supersequence language. -/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence

-- The two orders need three letters, not four: the subsequences may overlap.
example : shortestCommonSupersequenceDec
    (bitEncode (([[false, true], [true, false]], 3) : ShortestCommonSupersequenceInstance)) =
      true := by
  have h : ShortestCommonSupersequenceFeasible ([[false, true], [true, false]], 3) := by
    refine ⟨[false, true, false], le_rfl, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨List.sublist_append_left [false, true] [false], .cons false (.refl _)⟩
  simp [shortestCommonSupersequenceDec, h]

example : ¬ ShortestCommonSupersequenceFeasible ([[false, true], [true, false]], 2) := by
  rintro ⟨w, hw, hall⟩
  have h₁ := (hall [false, true] (by simp)).eq_of_length_le hw
  have h₂ := (hall [true, false] (by simp)).eq_of_length_le hw
  exact Bool.false_ne_true (List.cons.inj (h₁.trans h₂.symm)).1

example : shortestCommonSupersequenceDec [] = false := rfl
