/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # The Pearson identity for the generalized Charlier lattice weight -/

noncomputable section

namespace CharlierLattice

/-- The generalized Charlier weight at a nonnegative integer `k` is $a^k / ((b)_k k!)$,
where $(b)_k$ is the rising factorial. The weight is zero at negative indices and when the
denominator vanishes. -/
@[expose] public def weight (a b : ℝ) (k : ℤ) : ℝ :=
  if k < 0 then 0 else a ^ k.toNat / ((ascPochhammer ℝ k.toNat).eval b * k.toNat.factorial)

private theorem weight_nat (a b : ℝ) (k : ℕ) :
    weight a b k = a ^ k / ((ascPochhammer ℝ k).eval b * k.factorial) := by
  simp [weight]

private theorem recurrence (a b : ℝ) (hb : 0 < b) (k : ℕ) :
    a * weight a b ((k : ℤ) - 1) = (k : ℝ) * (k + b - 1) * weight a b k := by
  cases k with
  | zero => simp [weight]
  | succ n =>
    have hc : 0 < ((n : ℝ) + 1) * (b + n) :=
      mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos)
        (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg n))
    have he : (n : ℝ) + 1 + b - 1 = b + n := by
      rw [add_right_comm, add_sub_cancel_right, add_comm]
    rw [show (n.succ : ℤ) - 1 = n by simp, weight_nat, weight_nat, ascPochhammer_succ_eval,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, he, pow_succ', ← mul_div_assoc,
      ← mul_div_assoc]
    rw [show (ascPochhammer ℝ n).eval b * (b + n) * ((n + 1 : ℝ) * n.factorial) =
        (n + 1 : ℝ) * (b + n) * ((ascPochhammer ℝ n).eval b * n.factorial) by ac_rfl,
      mul_div_mul_left _ _ hc.ne']

/-- For positive real `a` and `b`, the generalized Charlier weights satisfy the Pearson identity
`a * w(k - 1) = k * (k + b - 1) * w(k)` at every nonnegative integer `k`, with `w(-1) = 0`
and rising factorial of order zero equal to one. Positivity of `a` specifies the weight family;
the recurrence itself only needs positivity of `b`.

Source: Christophe Smet and Walter Van Assche, “Orthogonal polynomials on a bi-lattice,”
Constructive Approximation 36 (2012), 215–242, doi:10.1007/s00365-011-9145-8;
arXiv:1101.1817v1, Section 2.1, (2.1)–(2.2), p. 4 (not read; unverified). -/
public theorem pearson (a b : ℝ) (_ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    weight a b (-1) = 0 ∧ (ascPochhammer ℝ 0).eval b = 1 ∧
      a * weight a b ((k : ℤ) - 1) = (k : ℝ) * (k + b - 1) * weight a b k :=
  ⟨by simp [weight], by simp, recurrence a b hb k⟩

end CharlierLattice
