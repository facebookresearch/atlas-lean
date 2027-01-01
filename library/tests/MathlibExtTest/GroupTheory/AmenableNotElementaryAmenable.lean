/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmenableNotElementaryAmenable

/-! # Tests for the counterexample to Kourovka Problem 8.6 -/

namespace MathlibExtTest.GroupTheory.AmenableNotElementaryAmenable

open MathlibExt.GroupTheory.AmenableNotElementaryAmenableKourovka8Problem6Wanted
open MathlibExt.GroupTheory.ElementaryAmenableVirtuallySolvableKourovka16Problem52Wanted
  (IsElementaryAmenable)

-- The two classes agree on finite groups.
private theorem iff_of_finite (G : Type) [Group G] [Finite G] :
    IsAmenable G ↔ IsElementaryAmenable G :=
  ⟨fun _ ↦ .of_finite G, fun _ ↦ isAmenable_of_finite G⟩

-- Hence the refutation supplies an infinite group on which they differ.
example : ∃ (G : Type) (_ : Group G), Infinite G ∧ ¬ (IsAmenable G ↔ IsElementaryAmenable G) := by
  by_contra! h
  refine amenableIffElementaryAmenable_refuted fun G _ ↦ ?_
  cases finite_or_infinite G
  · exact iff_of_finite G
  · exact h G _ ‹_›

end MathlibExtTest.GroupTheory.AmenableNotElementaryAmenable
