/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.PresentedGroup

import MathlibExt.GroupTheory.DihedralPresentations

/-!
# The infinite dihedral presentation
-/

namespace DihedralGroup

local notation "a" => FreeGroup.of true
local notation "b" => FreeGroup.of false
local notation "R₂" => ({a ^ 2, a * b * a * b} : Set (FreeGroup Bool))

/-- The presented group with generators `a`, `b` and relators `a²`, `abab` is infinite.

Source: [J. S. Milne, *Group Theory* (version 4.01, Chapter 2, Exercise 2-6(b), p. 42)
(not read; unverified)][milne2025gt]. -/
public theorem infinite_presentation : Infinite (PresentedGroup R₂) := by
  let R := rotationReflectionRelators 0
  have hlift (w : FreeGroup Bool) :
      FreeGroup.lift (PresentedGroup.of (rels := R)) w = PresentedGroup.mk R w :=
    (FreeGroup.lift_unique (PresentedGroup.mk R) (fun _ => rfl)).symm
  have hrel (w : FreeGroup Bool) (hw : w ∈ R₂) :
      FreeGroup.lift (PresentedGroup.of (rels := R)) w = 1 := by
    rw [hlift]
    apply PresentedGroup.one_of_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> simp [R, rotationReflectionRelators]
  let f := PresentedGroup.toGroup hrel
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective R q
    exact ⟨PresentedGroup.mk R₂ w, hlift w⟩
  exact Infinite.of_surjective _ ((rotationReflectionEquiv 0).surjective.comp hf)

end DihedralGroup
