/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matroid.SkewLinear
import Mathlib.Algebra.Field.Rat
import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Basic

open Matroid

namespace SkewLinearMatroidTests

private abbrev point := freeOn (Set.univ : Set Unit)

-- One nonzero vector suffices, without commutativity of the division ring.
private def pointRep (D : Type*) [DivisionRing D] : DivisionRingRepresentation D point where
  V := Dᵐᵒᵖ
  vec := fun _ ↦ 1
  indep_iff S := by
    rw [freeOn_indep_iff, LinearIndepOn, linearIndependent_subsingleton_index_iff]
    exact iff_of_true (Set.subset_univ _) (fun _ ↦ one_ne_zero)

example : IsSkewLinear.{0, 0, 0} point := by
  have h : Matroid.IsLinear.{0, 0, 0} point := by
    rw [Matroid.isLinear_iff]
    exact ⟨ℚ, inferInstance, (isRepresentableOver_iff ℚ point).mpr ⟨pointRep ℚ⟩⟩
  exact h.isSkewLinear

-- The ground set need not be the whole ambient type. A loop can be sent to zero.
example : IsRepresentableOver.{0, 0, 0} ℚ (loopyOn ({false} : Set Bool)) := by
  rw [isRepresentableOver_iff]
  refine ⟨{ V := ℚᵐᵒᵖ, vec := 0, indep_iff := ?_ }⟩
  intro S
  rw [loopyOn_indep_iff, Set.image_eq_empty, linearIndepOn_zero_iff]

-- Treating the vectors as an image set instead of a family would lose this constraint.
example {D : Type*} [DivisionRing D]
    (R : DivisionRingRepresentation D (freeOn (Set.univ : Set Bool))) :
    R.vec ⟨true, Set.mem_univ _⟩ ≠ R.vec ⟨false, Set.mem_univ _⟩ := by
  intro heq
  have hinj := R.injOn (S := Set.univ) (freeOn_indep (Set.subset_univ _))
  have h : true = false := congrArg Subtype.val (hinj (Set.mem_univ _) (Set.mem_univ _) heq)
  cases h

end SkewLinearMatroidTests
