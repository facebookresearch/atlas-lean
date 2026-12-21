/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceInitialZero
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

open MetaMathlibExt

-- The sequence n has initial pair (0, 1) and determinant -1 modulo 3.
example : IsRegularMod (fun n : ℕ => (n : ℤ)) 3 := by
  by_contra h
  exact (by decide : ¬ (0 : ZMod 3) * 2 - 1 ^ 2 = 0)
    (not_isRegularMod_iff_cast_det_eq_zero.mp h)

example : ¬ (3 : ℤ) ∣ (fun n : ℕ => (n : ℤ)) 1 := by decide

-- The sequence 3n has initial pair (0, 3) and determinant -9 modulo 3.
example : ¬ IsRegularMod (fun n : ℕ => 3 * (n : ℤ)) 3 := by
  apply not_isRegularMod_iff_cast_det_eq_zero.mpr
  decide

example : (3 : ℤ) ∣ (fun n : ℕ => 3 * (n : ℤ)) 1 := by decide

-- Client: w(n) = n has recurrence w(n+2) = 2w(n+1) - w(n).
example : ¬ IsRegularMod (fun n : ℕ => (n : ℤ)) 3 ↔ (3 : ℤ) ∣ 1 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact not_isRegularMod_iff_of_dvd_zero (a := 2) (b := -1) (p := 3)
    (fun n => by push_cast; ring) (by norm_num) (by norm_num)
