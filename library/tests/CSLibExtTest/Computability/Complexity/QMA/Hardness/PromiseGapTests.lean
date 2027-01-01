/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.Hardness.PromiseGap
public import CSLibExt.Computability.Complexity.QMA.Hardness.Padding

/-!
# Tests: the promise gap of an amplified verifier and padding
-/

@[expose] public section

namespace Cslib.Complexity.Classes.Tests

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QMA.Hardness

/-! The thresholds are explicit rationals. -/

example : gapLow 3 10 = 1 / 4096 := by norm_num [gapLow]

example : gapHigh 3 10 = 1023 / 524288 := by norm_num [gapHigh]

/-! With $T = 3$ and $P = 10$ the hypothesis $64 (T + 1)^2 \le 2^P$ holds with equality, and the
gap is at least $1 / 1024$. -/

example : 1 / 1024 ≤ gapHigh 3 10 - gapLow 3 10 := by
  have h := gapLow_add_le_gapHigh (T := 3) (P := 10) (by norm_num)
  norm_num at h ⊢
  linarith

/-! The error exponent of the zero polynomial is $64$, and it beats $T = 0$. -/

example : (gapExponent 0).eval 5 = 64 := by simp [eval_gapExponent]

example : 64 * (0 + 1) ^ 2 ≤ 2 ^ (gapExponent 0).eval 7 :=
  pow_two_gapExponent_ge (by simp)

/-! Padding appends exactly one gate, and the identity gate acts trivially. -/

example : (padGates []).length = 1 := rfl

example (ψ : Fin (2 ^ 3) → ℂ) : applyGate 3 idGate ψ = ψ := applyGate_idGate (by norm_num) ψ

/-! The amplified verifier is never empty. -/

example (k t n m a : ℕ) (gs : List QGate) : 1 ≤ (kfoldGates k t n m a gs).length :=
  one_le_length_kfoldGates k t n m a gs

end Cslib.Complexity.Classes.Tests
