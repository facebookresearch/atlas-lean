/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBoundDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBound

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocations
  (CodeGenerationUnfixedVariableLocationsFeasible)

/-- One instruction whose target is the one variable, memory size `M`. -/
private abbrev oneJump (M : ℕ) : CodeGenerationUnfixedVariableLocationsFixedBoundInstance :=
  (1, [(1, 0)], M)

example (i : CodeGenerationUnfixedVariableLocationsFixedBoundInstance) :
    codeGenerationUnfixedVariableLocationsFixedBoundDec (bitEncode i) = true ↔
      WellFormed i ∧ CodeGenerationUnfixedVariableLocationsFixedBoundFeasible i := by
  simp [codeGenerationUnfixedVariableLocationsFixedBoundDec, bitDecode_bitEncode]

/-- The fixed bound is `B = 31`. -/
example : withBound (oneJump 2) = (1, [(1, 0)], 31, 2) := rfl

/-- The instruction at `1` reaches the variable at `2` within `31` bytes. -/
private theorem oneJump_two_feasible :
    CodeGenerationUnfixedVariableLocationsFixedBoundFeasible (oneJump 2) :=
  ⟨Sum.elim (fun _ => 1) (fun _ => 2), by decide, by decide, by decide,
    fun x => by fin_cases x; exact Or.inl (by decide)⟩

/-- One byte of memory cannot hold both the instruction and the variable. -/
private theorem oneJump_one_infeasible :
    ¬ CodeGenerationUnfixedVariableLocationsFixedBoundFeasible (oneJump 1) := by
  rintro ⟨f, hb, hinj, -⟩
  have h1 := hb (Sum.inl ⟨0, by decide⟩)
  have h2 := hb (Sum.inr ⟨0, by decide⟩)
  change (1 ≤ _ ∧ _ ≤ 1) at h1
  change (1 ≤ _ ∧ _ ≤ 1) at h2
  exact absurd (hinj (show f (Sum.inl ⟨0, by decide⟩) = f (Sum.inr ⟨0, by decide⟩) by omega))
    (by simp)

/-- The decision problem accepts the encoding of `oneJump 2`. -/
example : codeGenerationUnfixedVariableLocationsFixedBoundDec (bitEncode (oneJump 2)) = true := by
  have hw : WellFormed (oneJump 2) := by
    unfold WellFormed CodeGenerationUnfixedVariableLocations.WellFormed withBound; decide
  simp [codeGenerationUnfixedVariableLocationsFixedBoundDec, bitDecode_bitEncode, hw,
    oneJump_two_feasible]

/-- It rejects the encoding of the well-formed instance `oneJump 1`. -/
example : WellFormed (oneJump 1) ∧
    codeGenerationUnfixedVariableLocationsFixedBoundDec (bitEncode (oneJump 1)) = false := by
  refine ⟨?_, ?_⟩
  · unfold WellFormed CodeGenerationUnfixedVariableLocations.WellFormed withBound; decide
  · simp [codeGenerationUnfixedVariableLocationsFixedBoundDec, bitDecode_bitEncode,
      oneJump_one_infeasible]

/-- Malformed: a target naming a missing variable, or memory size `0`. -/
example :
    ¬ WellFormed ((1, [(1, 1)], 2) : CodeGenerationUnfixedVariableLocationsFixedBoundInstance) ∧
    ¬ WellFormed ((1, [(1, 0)], 0) : CodeGenerationUnfixedVariableLocationsFixedBoundInstance) := by
  unfold WellFormed CodeGenerationUnfixedVariableLocations.WellFormed withBound; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : codeGenerationUnfixedVariableLocationsFixedBoundDec [true] = false := by
  have h : bitDecode (α := CodeGenerationUnfixedVariableLocationsFixedBoundInstance) [true] =
    none := rfl
  simp [codeGenerationUnfixedVariableLocationsFixedBoundDec, h]

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBound
