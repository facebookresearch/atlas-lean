/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence
import MathlibExt.NumberTheory.Recurrences.CohnSquareFibonacci
import MathlibExt.NumberTheory.Recurrences.SquareFibonacciLucas
import Mathlib.Tactic

/-!
# Fibonacci and Lucas terms that are squares of terms of the other sequence

## References

* A. Daşdemir and A. Emin, [*Fibonacci or Lucas numbers that are products of two Lucas numbers or two Fibonacci numbers*](https://arxiv.org/pdf/2312.02577v1#page=8),
  Corollaries 2 and 3, p. 8.
-/

namespace MetaMathlibExt

private theorem lucas_large {n : ℕ} (hn : 6 ≤ n) : 12 < lucasNumber n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 6 + k = (5 + k) + 1 by omega, lucasNumber_add_one_eq_fib_add_fib]
  have H := Nat.fib_mono (by omega : 7 ≤ 5 + k + 2)
  have : Nat.fib 7 = 13 := by decide
  omega

/-- **Fibonacci numbers that are squares of Lucas numbers.** The only value is $1$, from
$F_1=F_2=L_1^2$. Both indices may range over all nonnegative integers.

Source: A. Daşdemir and A. Emin, [*Fibonacci or Lucas numbers that are products of two Lucas numbers or two Fibonacci numbers*](https://arxiv.org/pdf/2312.02577v1#page=8),
Corollary 2, p. 8 (positive indices). The zero-index cases are proved here. -/
public theorem fib_eq_lucasNumber_sq_iff (m n : ℕ) :
    Nat.fib m = lucasNumber n ^ 2 ↔ (m = 1 ∨ m = 2) ∧ n = 1 := by
  constructor
  · intro h
    have hm : m ≤ 12 := by
      rcases Nat.eq_zero_or_pos m with rfl | H
      · decide
      · have := cohn_square_fibonacci m _ H h; omega
    have hn : n ≤ 5 := by
      by_contra! H
      have hb := Nat.fib_mono hm
      have hl := lucas_large H
      have : Nat.fib 12 = 144 := by decide
      nlinarith
    interval_cases m <;> interval_cases n <;> revert h <;> decide +kernel
  · rintro ⟨rfl | rfl, rfl⟩ <;> decide

/-- **Lucas numbers that are squares of Fibonacci numbers.** The only values are $1$ and $4$,
with $L_1=F_1^2=F_2^2$ and $L_3=F_3^2$.

Source: A. Daşdemir and A. Emin, [*Fibonacci or Lucas numbers that are products of two Lucas numbers or two Fibonacci numbers*](https://arxiv.org/pdf/2312.02577v1#page=8),
Corollary 3, p. 8 (positive indices). The zero-index cases are proved here. -/
public theorem lucasNumber_eq_fib_sq_iff (m n : ℕ) :
    lucasNumber m = Nat.fib n ^ 2 ↔ (m = 1 ∧ (n = 1 ∨ n = 2)) ∨ (m = 3 ∧ n = 3) := by
  constructor
  · intro h
    have hm : m ≤ 3 := by
      rcases Nat.eq_zero_or_pos m with rfl | H
      · decide
      · have := cohn_square_lucas m _ H h; omega
    have hn : n ≤ 3 := by
      by_contra! H
      have hb := Nat.fib_mono (by omega : 4 ≤ n)
      have : Nat.fib 4 = 3 := by decide
      have hl : lucasNumber m ≤ 4 := by interval_cases m <;> decide
      nlinarith
    interval_cases m <;> interval_cases n <;> revert h <;> decide +kernel
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩) <;> decide

end MetaMathlibExt
