/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.BooleanFunctions.RestrictionTableTest

/-! # Both polarities must occur in every qualifying face -/

namespace CSLibExtTest.RestrictionTable

open RestrictionTableTest

-- The two-bit AND is nonconstant on the whole square, but fixing the first input to zero
-- already yields a constant edge. This distinguishes two neighboring cutoffs.
example : check 2 (fun x : Fin 2 → Bool => x 0 && x 1) = true ∧
    check 1 (fun x : Fin 2 → Bool => x 0 && x 1) = false := by decide

-- A proper face not containing a zero matters just as much as one not containing a one.
example : check 1 (fun x : Fin 2 → Bool => x 0 || x 1) = false := by decide

-- In width zero there is one row but no positive-dimensional face.
example : check 0 (fun _ : Fin 0 → Bool => true) = false ∧
    check 1 (fun _ : Fin 0 → Bool => true) = true := by decide

example : check 1 (fun x : Fin 3 → Bool => decide ((Finset.univ.filter fun i => x i).card % 2 = 1))
    = true := (parity_passes 3 1).mpr (by decide)

-- The bridge to CSLib's `Agrees`: with the first bit fixed to true and the second free, both
-- values of the free bit give rows of the face, and a row disagreeing on the fixed bit does not.
private def firstTrue : Fin 2 → Option Bool := fun i => if i = 0 then some true else none
private def row (a b : Bool) : Fin 2 → Bool := fun i => if i = 0 then a else b

example : row true false ∈ face firstTrue ∧ row true true ∈ face firstTrue ∧
    row false true ∉ face firstTrue :=
  ⟨(mem_face_iff _ _).mpr (by decide), (mem_face_iff _ _).mpr (by decide),
    fun h => absurd ((mem_face_iff _ _).mp h) (by decide)⟩

end CSLibExtTest.RestrictionTable
