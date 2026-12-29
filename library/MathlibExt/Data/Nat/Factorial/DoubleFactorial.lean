/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Double factorials as products of odd numbers

The product of the first `n` odd numbers is `(2 * n - 1)‼`, which includes the empty product.
-/

public section

namespace Nat

open Finset

/-- **Recursion for the double factorial of an odd number.** For every natural number $n$,
$(2(n+1)-1)!! = (2n+1)\,(2n-1)!!$. For $n = 0$ the subtraction gives $0$, and $0!! = 1$. -/
theorem doubleFactorial_two_mul_succ_sub_one (n : ℕ) :
    doubleFactorial (2 * (n + 1) - 1) = (2 * n + 1) * doubleFactorial (2 * n - 1) := by
  cases n with
  | zero => rfl
  | succ n => exact doubleFactorial_add_two (2 * n + 1)

/-- **The product of the first odd numbers.** For every natural number $n$,
$(2n-1)!! = \prod_{i<n}(2i+1)$. For $n = 0$ the subtraction gives $0$, and both sides are $1$. -/
theorem doubleFactorial_two_mul_sub_one (n : ℕ) :
    doubleFactorial (2 * n - 1) = ∏ i ∈ range n, (2 * i + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [doubleFactorial_two_mul_succ_sub_one, ih, prod_range_succ, Nat.mul_comm]

end Nat
