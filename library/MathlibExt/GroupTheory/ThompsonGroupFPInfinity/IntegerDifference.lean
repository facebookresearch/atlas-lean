/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Abel

/-!
# Differences of two-sided sequences

The forward difference is onto, and its kernel is the constant sequences.
An antiderivative is obtained by summing outwards from index zero, with a
minus sign on the negative half-line.
-/

public section

namespace ThompsonHomology

variable {A : Type*} [AddCommGroup A]

private def primitive (f : ℤ → A) : ℤ → A
  | .ofNat n => ∑ i ∈ Finset.range n, f (i : ℤ)
  | .negSucc n => -(∑ i ∈ Finset.range (n + 1), f (.negSucc i))

/-- Every two-sided sequence is the forward difference of another one. -/
theorem exists_primitive (f : ℤ → A) : ∃ p : ℤ → A, ∀ t, p (t + 1) - p t = f t := by
  refine ⟨primitive f, ?_⟩
  rintro (n | n)
  · change (∑ i ∈ Finset.range (n + 1), f (i : ℤ)) - _ = _
    simp [primitive, Finset.sum_range_succ]
  · cases n with
    | zero => simp [primitive]
    | succ n =>
      change -(∑ i ∈ Finset.range (n + 1), f (.negSucc i)) -
        (-(∑ i ∈ Finset.range ((n + 1) + 1), f (.negSucc i))) = f (.negSucc (n + 1))
      rw [Finset.sum_range_succ _ (n + 1)]
      abel

omit [AddCommGroup A] in
/-- Vanishing of the forward difference means the sequence is constant. -/
theorem eq_at_zero_of_period_one {f : ℤ → A} (hf : ∀ t, f (t + 1) = f t) (z : ℤ) :
    f z = f 0 := by
  simpa using (show Function.Periodic f 1 from hf).int_mul_eq z

end ThompsonHomology
