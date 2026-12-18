/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Algebra.Ring.Divisibility.Basic
import MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility
import MathlibExt.NumberTheory.Recurrences.SubsequenceSecondOrderRecurrence

/-! # Lucas divisibility at multiples of an index

Along a subsequence of stride $m$, reducing the recurrence modulo $V_m$ expresses every
odd-indexed term through the previous odd-indexed term. Since the first is $V_m$, all are
multiples of $V_m$.
-/

namespace MetaMathlibExt

private theorem dvd_companion_odd_multiple (L : LucasSequenceParams) {m : ℕ} (hm : 0 < m)
    (k : ℕ) : lucasV L m ∣ lucasV L (m * (2 * k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (subsequence_secondOrderRecurrence L (lucasV L) (fun _ => rfl) m 0 hm).1 (2 * k + 1)
    simp only [Nat.add_zero] at h
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, h]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)

/-- **Divisibility of Lucas sequences at divisible indices.** Let $U = U(P, Q)$ and
$V = V(P, Q)$ be the Lucas sequences with integer parameters $P$ and $Q \ne 0$, and let $m$ and
$n$ be natural numbers with $m \mid n$. Then $U_m \mid U_n$, and if moreover $n/m$ is odd, then
$V_m \mid V_n$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Proposition 2.3 (iii), (iv)
(`integers-2025-A107-prop-2-3`). -/
public theorem lucasU_dvd_and_lucasV_dvd_of_dvd
    (L : LucasSequenceParams) (m n : ℕ) (h : m ∣ n) :
    lucasU L m ∣ lucasU L n ∧ (Odd (n / m) → lucasV L m ∣ lucasV L n) := by
  refine ⟨(lucasU_two_mul_and_lucasU_dvd L).2.2 m n h, ?_⟩
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · simp_all
  · obtain ⟨d, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hm]
    rintro ⟨k, rfl⟩
    exact dvd_companion_odd_multiple L hm k

end MetaMathlibExt
