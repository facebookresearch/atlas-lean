/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Dense trailing-update cost convention for Householder QR

For an `m × n` matrix with `n ≤ m`, Demmel's Householder QR loop schedules `min (m - 1) n`
trailing updates. Charging four operations per trailing entry gives the leading term
`2mn² - ⅔n³` for their total. When `m = n > 0`, the loop omits the last `1 × 1` term of the
lecture's cost sum. The charge excludes constructing the normals and explicitly forming `Q`;
it is neither a count of executed floating-point operations nor a model of rounding errors.

Source: J. W. Demmel, Math 221, Fall 2024, Lecture 7 (4 October 2024), lines 222–242:
https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_07.txt
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.Matrix.QR

/-- The sum of `4 (m - k)(n - k)` over the zero-based steps `0 ≤ k < min (m - 1) n`, with
natural-number subtraction. Each scheduled step charges four operations per entry of its
`(m - k) × (n - k)` trailing block, even for an identity step. Constructing the normals and
explicitly forming `Q` are not charged. For `m = n > 0` the final `4 · 1 · 1` term of Demmel's
cost sum is not scheduled. -/
def householderUpdateCost (m n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (min (m - 1) n), 4 * (m - k) * (n - k)

private theorem partial_charge (m n t : ℕ) (hm : t ≤ m) (hn : t ≤ n) :
    3 * (∑ k ∈ Finset.range t, 4 * (m - k) * (n - k) : ℕ) =
      (12 * (m : ℤ) * n * t - 6 * (m + (n : ℤ)) * t * (t - (1 : ℤ)) +
        2 * t * (t - (1 : ℤ)) * (2 * t - (1 : ℤ))) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih (by omega) (by omega)]
    push_cast [Nat.cast_sub (by omega : t ≤ m), Nat.cast_sub (by omega : t ≤ n)]
    ring

/-- For `n ≤ m`, let `C` be the dense trailing-update charge `householderUpdateCost m n`.
Then `3C = 6mn² - 2n³ + 6mn + 2n - δ`, where `δ = 12` if `m = n > 0` and `δ = 0` otherwise.
The correction removes three times the charge for the unscheduled `1 × 1` update. The cubic
part of `C` is `2mn² - ⅔n³`: it is the leading term of this charge, not an exact count of
floating-point operations executed by an implementation. -/
theorem three_mul_householderUpdateCost {m n : ℕ} (hmn : n ≤ m) :
    3 * (householderUpdateCost m n : ℤ) =
      6 * (m : ℤ) * n ^ 2 - 2 * (n : ℤ) ^ 3 + 6 * m * n + 2 * n -
        (if m = n ∧ 0 < n then 12 else 0) := by
  have h := partial_charge m n (min (m - 1) n) (by omega) (by omega)
  unfold householderUpdateCost
  rw [h]
  by_cases he : m = n
  · subst m
    cases n with
    | zero => decide
    | succ n =>
      rw [show min (n + 1 - 1) (n + 1) = n by omega]
      simp only [Nat.cast_succ, true_and, Nat.zero_lt_succ, ite_true]
      ring
  · rw [show min (m - 1) n = n by omega]
    simp only [he, false_and, ite_false, sub_zero]
    ring

end MathlibExt.LinearAlgebra.Matrix.QR
