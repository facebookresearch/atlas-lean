/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Cloud

/-! # Tests for the tour encoding -/

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete RectilinearTravelingSalesman

private def square : List Diamond :=
  [⟨(0, 0), 1⟩, ⟨(1, 1), 1⟩, ⟨(0, 1), 1⟩, ⟨(1, 0), 1⟩]

private def visit (i : Block.Index fun _ : Unit => 4) : Diamond :=
  ⟨![(0, 0), (1, 0), (1, 1), (0, 1)] i.2, 1⟩

-- The list starts with a diagonal. A tour follows the sides instead.
example : rectilinearTravelingSalesmanDec (bitEncode (cloud square)) = true := by
  apply (Block.cloud_iff (n := fun _ : Unit => 4) (by decide) 1 1 visit
    (by decide) ?_ square (by simp [square]) (by decide)).mpr
  · refine ⟨1, fun _ => .inl rfl, Set.bijOn_univ.mpr (Equiv.refl Unit).bijective, ?_⟩
    rintro ⟨⟩ _ ⟨⟩ _
    exact .rfl
  · rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
    simp only [ne_eq, Sigma.mk.inj_iff, heq_eq_eq]
    unfold Contact Block.Adj Block.Next
    revert i j
    decide +kernel

example : (cloud square).2 = 8 := by decide
example : GeometricTravelingSalesman.point (site ⟨(-2, 1), 5⟩) = (-4, 2) := by decide
