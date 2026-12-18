/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Tactic

/-!
# Common Fibonacci and Lucas numbers

## References

* A. Daşdemir and A. Emin, [*Fibonacci or Lucas numbers that are products of two Lucas numbers or two Fibonacci numbers*](https://arxiv.org/pdf/2312.02577v1#page=7),
  Corollary 1, pp. 7–8.
-/

namespace MetaMathlibExt

/-- **Common Fibonacci and Lucas numbers.** The equality $F_m=L_n$ holds at precisely four
nonnegative index pairs. The common values are $1$, $2$ and $3$.

Source: A. Daşdemir and A. Emin, [*Fibonacci or Lucas numbers that are products of two Lucas numbers
or two Fibonacci numbers*](https://arxiv.org/pdf/2312.02577v1#page=7), Corollary 1, pp. 7–8. The
source restricts the indices to positive integers; the extension to index zero, which adds
$F_3=L_0=2$, is derived here. -/
public theorem fib_eq_lucasNumber_iff (m n : ℕ) :
    Nat.fib m = lucasNumber n ↔ (m, n) = (1, 1) ∨ (m, n) = (2, 1) ∨
      (m, n) = (3, 0) ∨ (m, n) = (4, 2) := by
  constructor
  · intro h
    have hn : n ≤ 2 := by
      by_contra! H
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
      rw [Nat.add_comm 1 k, lucasNumber_add_one_eq_fib_add_fib] at h
      have h₁ := Nat.fib_pos.mpr (by omega : 0 < k)
      have h₂ := Nat.fib_lt_fib_succ (by omega : 2 ≤ k)
      rcases le_or_gt m (k + 2) with hm | hm
      · have := Nat.fib_mono hm; omega
      · have hb := Nat.fib_mono (by omega : k + 3 ≤ m)
        rw [Nat.fib_add_two (n := k + 1)] at hb
        change Nat.fib (k + 1) + Nat.fib (k + 2) ≤ Nat.fib m at hb
        omega
    have hm : m ≤ 4 := by
      by_contra! H
      have hb := Nat.fib_mono (by omega : 5 ≤ m)
      interval_cases n <;> norm_num [lucasNumber, Nat.fib_add_two] at h hb <;> omega
    interval_cases n <;> interval_cases m <;> revert h <;> decide +kernel
  · rintro (H | H | H | H) <;> simp only [Prod.mk.injEq] at H <;>
      obtain ⟨rfl, rfl⟩ := H <;> decide +kernel

end MetaMathlibExt
