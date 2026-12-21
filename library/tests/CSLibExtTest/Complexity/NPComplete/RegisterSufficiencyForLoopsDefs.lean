/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RegisterSufficiencyForLoopsDefs

namespace MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyForLoops

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RegisterSufficiencyForLoopsInstance) :
    registerSufficiencyForLoopsDec (bitEncode i) = true ↔ WellFormed i ∧ RegisterSufficiencyForLoopsFeasible i := by
  simp [registerSufficiencyForLoopsDec, bitDecode_bitEncode]

/-- One variable fits in one register. -/
example :
    registerSufficiencyForLoopsDec
        (bitEncode ((2, [(0, 1)], 1) : RegisterSufficiencyForLoopsInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, fun _ => 0,
    fun u v h _ =>
    absurd (@Subsingleton.elim _ (inferInstanceAs (Subsingleton (Fin 1))) u v) h⟩

/-- Two variables live at the same time cannot share the one register. -/
example :
    WellFormed ((2, [(0, 1), (0, 1)], 1) : RegisterSufficiencyForLoopsInstance) ∧
      registerSufficiencyForLoopsDec
        (bitEncode ((2, [(0, 1), (0, 1)], 1) : RegisterSufficiencyForLoopsInstance)) = false := by
  have hf : ¬ RegisterSufficiencyForLoopsFeasible
      ((2, [(0, 1), (0, 1)], 1) : RegisterSufficiencyForLoopsInstance) := by
    rintro ⟨f, h⟩
    exact h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (Subsingleton.elim _ _)
      ⟨0, by decide, 0, by decide, rfl⟩
  exact ⟨by unfold WellFormed; decide,
    by simp [registerSufficiencyForLoopsDec, bitDecode_bitEncode, hf]⟩

/-- Lifetimes wrap around the loop: a variable alive at times `3` and `0` mod `4` overlaps one
alive at time `0`, but not one alive at time `2`. -/
example : Overlap 4 (3, 2) (0, 1) ∧ ¬ Overlap 4 (3, 2) (2, 1) := by
  unfold Overlap; decide

/-- A variable with an empty lifetime is malformed, although it fits in a register. -/
example :
    RegisterSufficiencyForLoopsFeasible ((2, [(0, 0)], 1) : RegisterSufficiencyForLoopsInstance) ∧
      registerSufficiencyForLoopsDec
        (bitEncode ((2, [(0, 0)], 1) : RegisterSufficiencyForLoopsInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 0)], 1) : RegisterSufficiencyForLoopsInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨fun _ => 0, fun u v h _ =>
    absurd (@Subsingleton.elim _ (inferInstanceAs (Subsingleton (Fin 1))) u v) h⟩,
    by simp [registerSufficiencyForLoopsDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : registerSufficiencyForLoopsDec [true] = false := by
  have h : bitDecode (α := RegisterSufficiencyForLoopsInstance) [true] = none := rfl
  simp [registerSufficiencyForLoopsDec, h]

end MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyForLoops
