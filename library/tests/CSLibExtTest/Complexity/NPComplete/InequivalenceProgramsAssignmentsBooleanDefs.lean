/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.InequivalenceProgramsAssignmentsBooleanDefs

namespace MetaMathlibExt.Complexity.NPComplete.InequivalenceProgramsAssignmentsBoolean

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open InequivalenceProgramsAssignments
  (InequivalenceProgramsAssignmentsInstance InequivalenceProgramsAssignmentsFeasible)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : InequivalenceProgramsAssignmentsInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : InequivalenceProgramsAssignmentsInstance) :
    inequivalenceProgramsAssignmentsBooleanDec (bitEncode i) = true ↔
      WellFormed i ∧ InequivalenceProgramsAssignmentsFeasible i := by
  simp [inequivalenceProgramsAssignmentsBooleanDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : InequivalenceProgramsAssignmentsInstance)
    (h : ¬ WellFormed i) : inequivalenceProgramsAssignmentsBooleanDec (bitEncode i) = false := by
  simp [inequivalenceProgramsAssignmentsBooleanDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : inequivalenceProgramsAssignmentsBooleanDec [true] = false := by
  have h : bitDecode (α := InequivalenceProgramsAssignmentsInstance) [true] = none := rfl
  simp [inequivalenceProgramsAssignmentsBooleanDec, h]

/-- `x₀ ← x₁` against the empty program, over `V = {0, 1}`. -/
example : inequivalenceProgramsAssignmentsBooleanDec (enc (2, [(0, 0, 0, 1, 1)], [], 2)) = true :=
  (accepts_encoding _).2 ⟨by
    unfold WellFormed InequivalenceProgramsAssignments.WellFormed; decide, id, 0, by decide⟩

/-- The value set must be `{0, 1}`: `|V| = 3` is malformed, so the instance is rejected. -/
example : inequivalenceProgramsAssignmentsBooleanDec (enc (2, [(0, 0, 0, 1, 1)], [], 3)) = false :=
  rejects_malformed _ (by unfold WellFormed InequivalenceProgramsAssignments.WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.InequivalenceProgramsAssignmentsBoolean
