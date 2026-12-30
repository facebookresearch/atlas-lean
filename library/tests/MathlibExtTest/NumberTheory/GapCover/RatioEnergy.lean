/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.RatioEnergy
import Mathlib.Tactic

open MathlibExt.NumberTheory.GapCover

-- The zero frequency at denominator one is retained.
example : exactEnergy 1 {1, 3} = 4 := by
  have h (x : ZMod 1) : ZMod.stdAddChar x = 1 := by
    rw [Subsingleton.elim x 0, AddChar.map_zero_eq_one]
  norm_num [exactEnergy, h, ZMod.card_units_eq_totient]

-- Both elements miss zero modulo two, even after starting at a nontrivial denominator.
example : exactEnergy 3 {1, 5} ≤ exactEnergy 6 {1, 5} := by
  have h := exactEnergy_amplify (f := 3) Nat.prime_two (by decide) {1, 5} (by decide)
  norm_num at h
  exact h

private def primes : Bool → ℕ
  | false => 3
  | true => 5

private instance instPrime (i : Bool) : Fact (primes i).Prime := by
  cases i <;> constructor <;> decide

private noncomputable def kernel (i : Bool) (x : ZMod (primes i)) : ℝ :=
  (if x = 1 then 1 else 0) - (if x = -1 then 1 else 0)

-- At q = 7 and p = 2 the two ratios are -1 mod 3 and 1 mod 5.
example : 1 ≤ (∏ i, (∑ u : (ZMod (primes i))ˣ, |kernel i u|) / (primes i : ℝ)) *
    (Real.sqrt (exactEnergy 15 {7}) * Real.sqrt (exactEnergy 15 {2})) := by
  have centered (i : Bool) : ∑ u : (ZMod (primes i))ˣ, kernel i u = 0 := by
    simp only [kernel, Finset.sum_sub_distrib, Units.val_eq_one, Units.val_eq_neg_one]
    simp
  have h := abs_sum_ratio_le primes (by intro a b; cases a <;> cases b <;> decide)
    {2} {7} (by decide) (by decide) kernel centered
  have h₁ : (7 : ZMod (primes false)) * (2 : ZMod (primes false))⁻¹ = -1 := by
    rw [← div_eq_mul_inv, div_eq_iff (by decide)]
    decide
  have h₂ : (7 : ZMod (primes true)) * (2 : ZMod (primes true))⁻¹ = 1 := by
    rw [← div_eq_mul_inv, div_eq_iff (by decide)]
    decide
  rw [Finset.sum_singleton, Finset.sum_singleton, Fintype.prod_bool, Fintype.prod_bool
    (fun i => primes i), show primes true * primes false = 15 by rfl] at h
  convert h using 1
  norm_num [kernel, h₁, h₂, show (-1 : ZMod (primes false)) ≠ 1 by decide,
    show (1 : ZMod (primes true)) ≠ -1 by decide]
