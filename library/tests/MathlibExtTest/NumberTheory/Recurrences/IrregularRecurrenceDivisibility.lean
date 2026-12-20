/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceDivisibility
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

open MetaMathlibExt

-- The constant sequences 3 and 1 both have determinant zero modulo 3.
private theorem const_irregular (c : ℤ) : ¬ IsRegularMod (fun _ => c) 3 := by
  exact not_isRegularMod_iff_cast_det_eq_zero.mpr (by simp [pow_two])

-- Check the two divisibility behaviors independently of the dichotomy theorem.
example (n : ℕ) : (3 : ℤ) ∣ (fun _ : ℕ => (3 : ℤ)) n := dvd_rfl

example (n : ℕ) : ¬ (3 : ℤ) ∣ (fun _ : ℕ => (1 : ℤ)) n := by norm_num

-- Exercise the public theorem on the same recurrences with coefficients a = 0 and b = 1.
private theorem const_dichotomy (c : ℤ) :
    (∀ n : ℕ, (3 : ℤ) ∣ (fun _ : ℕ => c) n) ∨ ∀ n : ℕ, ¬ (3 : ℤ) ∣ (fun _ : ℕ => c) n := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact dvd_all_or_not_dvd_all_of_not_isRegularMod (a := 0) (b := 1) (p := 3)
    (fun _ => by simp) (by norm_num) (const_irregular c)

example : ∀ n : ℕ, (3 : ℤ) ∣ (fun _ : ℕ => (3 : ℤ)) n :=
  (const_dichotomy 3).resolve_right (fun h => h 0 dvd_rfl)

example : ∀ n : ℕ, ¬ (3 : ℤ) ∣ (fun _ : ℕ => (1 : ℤ)) n :=
  (const_dichotomy 1).resolve_left (fun h => (by norm_num : ¬ (3 : ℤ) ∣ 1) (h 0))

private def evenTerms : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | n + 2 => 2 * evenTerms n

-- The initial determinant is 1 * 2 − 0², nonzero modulo 3 independently of the theorem.
example : IsRegularMod evenTerms 3 := by
  by_contra h
  have hdet := not_isRegularMod_iff_cast_det_eq_zero.mp h
  exact (by decide : (1 : ZMod 3) * 2 - 0 ^ 2 ≠ 0) (by simpa [evenTerms] using hdet)

example : IsRegularMod evenTerms 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact isRegularMod_of_legendreSym_eq_neg_one (a := 0) (b := 2) (p := 3)
    (fun n => by simp [evenTerms]) (by decide) (by norm_num) (by norm_num [evenTerms])
    (by norm_num)
