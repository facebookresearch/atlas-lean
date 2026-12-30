/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.PairedParseEvaluationsWithPricedRegisterPressure
public meta import CSLibExt.Computability.Languages.PairedParseEvaluationsWithPricedRegisterPressure

import Mathlib.Tactic
open ParsePressure

private def first (x : ℕ) : ℤ := 2 * (x : ℤ) * (x - 1 : ℤ) + (x % 2 : ℕ)
private def second (x : ℕ) : ℤ := 2 * (x : ℤ) * (x - 1 : ℤ)
private def ex := Parse.fork 0 0 (.tip first) (.tip second)
private theorem orderedFees : regular ex := by
  constructor <;> intro x y h
  · change first (x+1)-first x ≤ first (y+1)-first y
    simp only [first]; push_cast; ring_nf; omega
  · change second (x+1)-second x ≤ second (y+1)-second y
    simp only [second]; push_cast; nlinarith
example (x : ℕ) :
    (bill ex (false,(),()) x < bill ex (true,(),()) x) ↔ x % 2 = 0 := by
  change first x + second (x+1) + 0 < first (x+1) + second x + 0 ↔ _
  simp only [first,second]; push_cast; ring_nf; omega
example : Monotone (fun x => value ex (x+1) - value ex x) := convexBill ex orderedFees
