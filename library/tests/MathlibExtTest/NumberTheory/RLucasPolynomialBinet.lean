/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RLucasPolynomialBinet
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MetaMathlibExt Polynomial

private theorem roots_zero_two_injective : Function.Injective (![0, 2] : Fin 2 → ℚ) := by decide +kernel

private theorem zero_two_factorization :
    (X ^ (1 + 1) - C (2 : ℚ) * X ^ 1 - C 0 : ℚ[X]) =
      ∏ k : Fin 2, (X - C (![0, 2] k)) := by
  simp [Fin.prod_univ_two]
  ring

-- The distinct-zero formula includes a simple zero characteristic root, at n=0.
example (s : ℕ) : rLucasPolynomial 1 s (2 : ℚ) 0 0 = s + 1 := by
  rw [rLucasPolynomial_eq_sum_roots (r := 1) (by decide) s 2 0 ![0, 2]
    roots_zero_two_injective zero_two_factorization]
  rw [Fin.sum_univ_two]
  norm_num
  ring

-- At positive indices the zero-root contribution vanishes for every companion type.
example (s : ℕ) : rLucasPolynomial 1 s (2 : ℚ) 0 3 = 8 := by
  rw [rLucasPolynomial_eq_sum_roots (r := 1) (by decide) s 2 0 ![0, 2]
    roots_zero_two_injective zero_two_factorization]
  rw [Fin.sum_univ_two]
  norm_num
  ring

-- With `r = 1` the characteristic polynomial `X ^ 2 - 2 * X + 1` is the square of `X - 1`:
-- there are no simple zeros, and the double-zero formula reads `V_n = n * (1 - s) + 1 + s`.
example (s : ℕ) : rLucasPolynomial 1 s (2 : ℚ) (-1) 3 = 4 - 2 * s := by
  rw [rLucasPolynomial_eq_of_double_root (r := 1) (by decide) s 2 (-1) 1 one_ne_zero
    Fin.elim0 (fun a => a.elim0) (fun k => k.elim0) (by simp [map_ofNat]; ring)]
  simp
  ring

-- With `r = 2`, `X ^ 3 - 3 * X ^ 2 + 4 = (X - 2) ^ 2 * (X + 1)`. The formula, with the double
-- zero `2` and the simple zero `-1`, gives `V_3 = 23 - 4 * s`, which is
-- `x * V_2 + y * V_0 = 3 * 9 - 4 * (s + 1)`.
example (s : ℕ) : rLucasPolynomial 2 s (3 : ℚ) (-4) 3 = 23 - 4 * s := by
  rw [rLucasPolynomial_eq_of_double_root (r := 2) (by decide) s 3 (-4) 2 two_ne_zero ![-1]
    (fun a b _ => Subsingleton.elim (α := Fin 1) a b) (fun k => by fin_cases k; norm_num)
    (by simp [map_ofNat]; ring)]
  simp
  ring
