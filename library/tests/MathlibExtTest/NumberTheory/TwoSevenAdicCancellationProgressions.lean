/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoSevenAdicCancellationProgressions

open MetaMathlibExt PadicInt

example : letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ a b : ℤ_[7], toZModPow 3 a=246 ∧ toZModPow 3 b=286 ∧ a≠b := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨_,_,a,b,_,_,_,_,A,B,H,_⟩ :=
    two_seven_adic_progressions_control_cancellation_in_the_minus_five_field
  exact ⟨a,b,A,B,fun e ↦ H 1 (by decide) (congrArg (toZModPow 1) e)⟩
