/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.OracleThreeSATDefs

namespace MetaMathlibExt.Complexity.KeyTheorems.OracleThreeSATNEXPComplete

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SatisfiabilityOfBooleanExpressions

/-- With `r = m = 0` the formula `b₁` is variable `0`, read as `A(i₁)`. -/
example (A : (Fin 0 → Bool) → Bool) (z : Fin 0 → Bool) (i₁ i₂ i₃ : Fin 0 → Bool) :
    oracleAssign 0 0 A z i₁ i₂ i₃ 0 = A i₁ := rfl

/-- With `r = 1` and `m = 1`, variable `2` is the bit of `i₂` and variable `6` is `A(i₃)`. -/
example (A : (Fin 1 → Bool) → Bool) (z i₁ i₂ i₃ : Fin 1 → Bool) :
    oracleAssign 1 1 A z i₁ i₂ i₃ 2 = i₂ 0 ∧ oracleAssign 1 1 A z i₁ i₂ i₃ 6 = A i₃ :=
  ⟨rfl, rfl⟩

/-- The formula `b₁` with `r = m = 0` is well formed. -/
example : WellFormed ((0, 0, [(0, 0)]) : OracleThreeSatInstance) := by
  unfold WellFormed; decide

/-- A variable beyond `r + 3 m + 3` makes an instance malformed. -/
example : ¬ WellFormed ((0, 0, [(0, 3)]) : OracleThreeSatInstance) := by
  unfold WellFormed; decide

/-- The formula `b₁` with `r = m = 0` is satisfied by the constant oracle `true`. -/
example : oracleThreeSatDec (bitEncode ((0, 0, [(0, 0)]) : OracleThreeSatInstance)) = true := by
  simp only [oracleThreeSatDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, .var 0, rfl, fun _ => true, fun _ _ _ _ => rfl⟩

end MetaMathlibExt.Complexity.KeyTheorems.OracleThreeSATNEXPComplete
