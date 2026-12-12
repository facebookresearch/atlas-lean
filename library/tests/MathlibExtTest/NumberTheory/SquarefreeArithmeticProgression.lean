/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeArithmeticProgression
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for squarefree density in arithmetic progressions -/

open Filter MetaMathlibExt

-- A prime dividing the modulus to exponent two contributes no local exclusion here:
-- the progression consists of the integers with 2-adic valuation exactly one.
example : Asymptotics.IsEquivalent atTop
    (fun X : ℝ =>
      (((Finset.Icc 1 ⌊X⌋₊).filter (fun t : ℕ => Squarefree t ∧ (t : ℤ) ≡ -2 [ZMOD 4])).card : ℝ))
    (fun X : ℝ => (2 / Real.pi ^ 2) * X) := by
  have hg : Int.gcd (-2) 4 = 2 := by decide
  have hs : Squarefree (Int.gcd (-2) 4) := hg ▸ Nat.prime_two.squarefree
  have h := squarefree_count_arithmeticProgression_isEquivalent (-2) 4 (by decide) hs
  have hφ₄ : (4 : ℕ).totient = 2 := by decide
  have hφ₂ : (2 : ℕ).totient = 1 := by decide
  have hp : (4 : ℕ).primeFactors = {2} :=
    Nat.primeFactors_prime_pow (k := 2) (by decide) Nat.prime_two
  norm_num [hg, hp, hφ₄, hφ₂] at h
  convert h using 1
  funext X
  ring

-- Modulo six, the factor at three is 1 - 1/3, whereas the factor at two is 1.
example : Asymptotics.IsEquivalent atTop
    (fun X : ℝ =>
      (((Finset.Icc 1 ⌊X⌋₊).filter (fun t : ℕ => Squarefree t ∧ (t : ℤ) ≡ -3 [ZMOD 6])).card : ℝ))
    (fun X : ℝ => (1 / Real.pi ^ 2) * X) := by
  have hg : Int.gcd (-3) 6 = 3 := by decide
  have hs : Squarefree (Int.gcd (-3) 6) := hg ▸ Nat.prime_three.squarefree
  have h := squarefree_count_arithmeticProgression_isEquivalent (-3) 6 (by decide) hs
  have hφ₆ : (6 : ℕ).totient = 2 := by decide
  have hφ₂ : (2 : ℕ).totient = 1 := by decide
  have hp : (6 : ℕ).primeFactors = {2, 3} := calc
    _ = ({2} : Finset ℕ) ∪ {3} := by
      simpa only [Nat.prime_two.primeFactors, Nat.prime_three.primeFactors] using
        (Nat.primeFactors_mul (a := 2) (b := 3) (by decide) (by decide))
    _ = _ := by decide
  norm_num [hg, hp, hφ₆, hφ₂, Finset.prod_insert, Finset.prod_singleton] at h
  convert h using 1
  funext X
  ring
