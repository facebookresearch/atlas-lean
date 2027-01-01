/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.Automorphism.Triangular

/-!
# Tests for the triangular condition

A substitution fixes the lower letter and multiplies the upper letter on the left by it.
The two generators have different ranks, and only the lower one can be used in the multiplier.
-/

namespace MathlibExtTest.GroupTheory.FreeGroup.Automorphism

open MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal

private def shear : FreeGroup Bool →* FreeGroup Bool :=
  FreeGroup.lift fun i => if i then FreeGroup.of false * FreeGroup.of true else FreeGroup.of false

example : Function.Surjective shear := by
  apply filtered_surjective shear (fun i => if i then 1 else 0)
  intro i
  cases i with
  | false => refine ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, ?_⟩; simp [shear]
  | true =>
    refine ⟨FreeGroup.of false, Subgroup.subset_closure ⟨false, ?_, rfl⟩,
      1, Subgroup.one_mem _, ?_⟩
    · exact Nat.zero_lt_one
    · simp [shear]

end MathlibExtTest.GroupTheory.FreeGroup.Automorphism
