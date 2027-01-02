/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sums of products over an antidiagonal

For a natural number `n`, the products `i j` over the pairs with `i + j = n` add up to
`(n ^ 3 - n) / 6`, the binomial coefficient `C(n + 1, 3)`.

## Main results

* `Finset.Nat.sum_antidiagonal_natCast_mul`: in a division ring of characteristic zero,
  `∑ (i, j) with i + j = n, i j = (n ^ 3 - n) / 6`.
-/

@[expose] public section

namespace Finset.Nat

/-- **Sum of the products over an antidiagonal.** In a division ring `K` of characteristic
zero, for every natural number `n`, `∑ (i, j) with i + j = n, i j = (n ^ 3 - n) / 6`. The case
of a field of characteristic zero is a special case.

Source: derived here, by induction on `n`. -/
theorem sum_antidiagonal_natCast_mul {K : Type*} [DivisionRing K] [CharZero K] (n : ℕ) :
    ∑ p ∈ antidiagonal n, (p.1 : K) * p.2 = ((n : K) ^ 3 - n) / 6 := by
  have hT : ∀ m : ℕ, (∑ p ∈ antidiagonal m, (p.2 : ℤ)) * 2 = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_antidiagonal_succ]
      push_cast
      linear_combination ih
  have key : ∀ m : ℕ, (∑ p ∈ antidiagonal m, (p.1 : ℤ) * p.2) * 6 = (m : ℤ) ^ 3 - m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_antidiagonal_succ]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, zero_add, add_mul, one_mul,
        Finset.sum_add_distrib]
      linear_combination ih + 3 * hT m
  have hK : (∑ p ∈ antidiagonal n, (p.1 : K) * p.2) * 6 = (n : K) ^ 3 - n := by
    have := congrArg (fun z : ℤ => (z : K)) (key n)
    push_cast at this
    exact this
  rw [eq_div_iff (OfNat.ofNat_ne_zero 6)]
  exact hK

end Finset.Nat
