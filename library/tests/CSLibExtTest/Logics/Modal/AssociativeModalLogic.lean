/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.AssociativeModalLogic
import Mathlib.Algebra.Group.Nat.Defs

namespace AssociativeModalLogicTest

open AssociativeModalLogic
open Cslib.Logic.Modal (Model Satisfies)

example : Frame.IsAssociative (Frame.ofSemigroup ℕ) := Frame.ofSemigroup_isAssociative ℕ

example : 6 ∈ Frame.diamond (Frame.ofSemigroup ℕ) {2} {3} :=
  ⟨2, 3, rfl, rfl, rfl⟩

-- This frame forgets its right input and negates its left input.
private def toggle : Frame Bool := Frame.ofRelation fun x y _ ↦ x = !y

example : ¬ Frame.IsAssociative toggle := by
  intro h
  obtain ⟨z, hz, _⟩ := (h false false false false).mp ⟨true, rfl, rfl⟩
  change false = !false at hz
  contradiction

private def p : Formula Unit := .atom ()
private def model : Model Bool signature Unit where
  toFrame := toggle
  v x _ := x = false

-- The two nestings differ at false, in CSLib's satisfaction relation.
example : Satisfies model false (binaryDiamond (binaryDiamond p p) p) := by
  rw [satisfies_binaryDiamond]
  refine ⟨true, false, ?_, rfl, rfl⟩
  change Satisfies model true (binaryDiamond p p)
  rw [satisfies_binaryDiamond]
  exact ⟨false, false, rfl, rfl, rfl⟩

example : ¬ Satisfies model false (binaryDiamond p (binaryDiamond p p)) := by
  rw [satisfies_binaryDiamond]
  rintro ⟨y, _, hy, _, he⟩
  change y = false at hy
  subst y
  change false = !false at he
  contradiction

end AssociativeModalLogicTest
