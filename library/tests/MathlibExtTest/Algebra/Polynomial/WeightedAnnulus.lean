/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.WeightedAnnulus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for a weighted root-free annulus -/

open Finset Polynomial WeightedAnnulus

/-- Both endpoint comparisons are equalities, and the constant term uses exponent $-2$.
The two weights away from index one sum to one. -/
example (z : ℂ) (lo : 2 < ‖z‖) (hi : ‖z‖ < 4) : 64 + 32 * z ^ 2 + z ^ 4 ≠ 0 := by
  let a (k : Fin 3) : ℂ := if k = 0 then 64 else if k = 1 then 32 else 1
  let d (k : Fin 3) := 2 * k.val
  have h := nonvanishing (n := 2) le_rfl a (by intro k; fin_cases k <;> norm_num [a])
    d rfl (fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide))
    1 (by decide) (by decide) (fun _ => 1 / 2) (by norm_num)
    (by norm_num [sum_erase_eq_sub (mem_univ _), Fin.sum_univ_succ]) 2 4 (by norm_num) (by norm_num)
    (by intro k hk; fin_cases k <;> norm_num at hk; norm_num [a, d])
    (by intro k hk; fin_cases k <;> norm_num at hk; norm_num [a, d]) z lo hi
  rw [eval_eq] at h
  simpa [Fin.sum_univ_succ, a, d, add_assoc] using h

/-- The same evaluation rule combines terms at repeated exponents. -/
example : eval (3 * Complex.I) (∑ _k : Fin 2, monomial 2 (1 : ℂ)) = -18 := by
  rw [eval_eq (n := 1) (fun _ => 1) (fun _ => 2)]
  norm_num [Fin.sum_univ_succ, mul_pow, Complex.I_sq]
