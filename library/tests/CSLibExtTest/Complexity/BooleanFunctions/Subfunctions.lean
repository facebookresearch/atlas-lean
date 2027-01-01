/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.BooleanFunctions.Subfunctions

/-! # Tests for the number of subfunctions on a block of variables -/

namespace Cslib.Complexity.BooleanFunctions.Subfunctions

open Finset

/-- The conjunction of two variables. -/
private def and2 : BooleanFunction 2 := fun x => x 0 && x 1

/-- With every variable free, the conjunction of two variables has exactly one subfunction. -/
example : numSubfunctions and2 univ = 1 :=
  numSubfunctions_univ and2

/-- With no variable free, the conjunction of two variables has at most two subfunctions. -/
example : numSubfunctions and2 ∅ ≤ 2 :=
  numSubfunctions_empty_le and2

/-- With no variable free, every subfunction of the conjunction of two variables is constant. -/
example (ρ : QueryComplexity.PartialAssignment 2) (y y' : (∅ : Finset (Fin 2)) → Bool) :
    subfunction and2 ∅ ρ y = subfunction and2 ∅ ρ y' :=
  subfunction_empty_eq and2 ρ y y'

/-- Four restrictions of three variables leave exactly the first one free. -/
example : (univ.filter fun ρ : QueryComplexity.PartialAssignment 3 => free ρ = {0}).card = 4 := by
  rw [card_restrictions_free_eq]
  rfl

/-- Fixing the second variable of the conjunction to `true` leaves the first variable itself. -/
example (y : ({0} : Finset (Fin 2)) → Bool) :
    subfunction and2 {0} (fun j => if j = 0 then none else some true) y = y ⟨0, by simp⟩ := by
  rw [subfunction_apply]
  simp [and2]

/-- The block counts of a family of two blocks of four variables are the counts on its blocks. -/
example (f : BooleanFunction 4) (V : Fin 2 → Finset (Fin 4)) (i : Fin 2) :
    blockNumSubfunctions f V i = numSubfunctions f (V i) := by
  rw [blockNumSubfunctions_def]

end Cslib.Complexity.BooleanFunctions.Subfunctions
