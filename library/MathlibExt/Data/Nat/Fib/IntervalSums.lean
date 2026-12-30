/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic.NormNum.NatFib

/-!
# Interval sums of odd- and even-indexed Fibonacci numbers

For `0 < m < n`, neither `∑_{k=m}^{n} F_{2k+1}` nor `∑_{k=m}^{n} F_{2k}` is a Fibonacci number
`F_r` with `r > 0`. (They equal `F_{2n+2} - F_{2m}` and `F_{2n+1} - F_{2m-1}`, which lie strictly between
consecutive Fibonacci numbers.)

## Main declarations

* `Nat.sum_Icc_fib_odd_ne_fib_and_sum_Icc_fib_even_ne_fib`
-/

@[expose] public section

open scoped BigOperators

private lemma sum_Icc_fib_two_mul_add (m n t : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    (∑ k ∈ Finset.Icc m n, Nat.fib (2 * k + t)) + Nat.fib (2 * m + t - 1) =
      Nat.fib (2 * n + t + 1) := by
  induction n, hmn using Nat.le_induction with
  | base =>
      rw [Finset.Icc_self, Finset.sum_singleton, add_comm, Nat.fib_add_one (by omega)]
  | succ n hmn ih =>
      rw [Finset.sum_Icc_succ_top (by omega), add_right_comm, ih,
        show 2 * (n + 1) + t = 2 * n + t + 1 + 1 by omega]
      exact Nat.fib_add_two.symm

namespace Nat

/-- For `0 < m < n`, the sums `∑_{k ∈ [m, n]} F_{2k+1}` and `∑_{k ∈ [m, n]} F_{2k}` are not equal to any
Fibonacci number `F_r` with `r > 0`. -/
theorem sum_Icc_fib_odd_ne_fib_and_sum_Icc_fib_even_ne_fib (m n : ℕ) (hm : LT.lt 0 m)
    (hmn : LT.lt m n) :
    (∀ r : ℕ, LT.lt 0 r →
      (∑ k ∈ Finset.Icc m n, Nat.fib (2 * k + 1)) ≠ Nat.fib r) ∧
    (∀ r : ℕ, LT.lt 0 r →
      (∑ k ∈ Finset.Icc m n, Nat.fib (2 * k)) ≠ Nat.fib r) := by
  have gap (t r : ℕ) : (∑ k ∈ Finset.Icc m n, fib (2 * k + t)) ≠ fib r := by
    intro heq
    let a := 2 * m + t - 1
    let b := 2 * n + t
    have hsum : fib r + fib a = fib (b + 1) := by
      rw [← heq]
      exact sum_Icc_fib_two_mul_add m n t hm hmn.le
    rcases le_or_gt r b with hr | hr
    · have hlt : fib a < fib (b - 1) := calc
        fib a < fib (a + 2) := by
          rw [fib_add_two]
          exact Nat.lt_add_of_pos_right (fib_pos.2 (by omega))
        _ ≤ fib (b - 1) := fib_mono (by omega)
      rw [add_comm, fib_add_one (by omega)] at hsum
      exact (Nat.add_lt_add_of_lt_of_le hlt (fib_mono hr)).ne hsum
    · have hpos : 0 < fib a := fib_pos.2 (by omega)
      have hle : fib (b + 1) ≤ fib r := fib_mono hr
      omega
  exact ⟨fun r _ => gap 1 r, fun r _ => gap 0 r⟩

end Nat
