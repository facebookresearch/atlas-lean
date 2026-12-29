/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.GCDMonoid.Nat

namespace MetaMathlibExt

public lemma factor_split {p A B k : ℕ} (hp : p.Prime) (hc : A.Coprime B)
    (hh : A * B = 2 * p * k ^ 2) : ∃ r s : ℕ,
    (A=r^2 ∧ B=2*p*s^2) ∨ (A=2*r^2 ∧ B=p*s^2) ∨
    (A=p*r^2 ∧ B=2*s^2) ∨ (A=2*p*r^2 ∧ B=s^2) := by
  obtain ⟨d, e, ⟨a, rfl⟩, ⟨b, rfl⟩, hde⟩ := Nat.dvd_mul.mp (show 2 * p ∣ A * B from ⟨_, hh⟩)
  rw [mul_mul_mul_comm, hde] at hh
  have hab := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos Nat.zero_lt_two hp.pos) hh
  have hcop : a.Coprime b := hc.symm.coprime_mul_left_right.symm.coprime_mul_left_right
  obtain ⟨r, rfl⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop) hab
  obtain ⟨s, rfl⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm)
    ((mul_comm ..).trans hab)
  refine ⟨r, s, ?_⟩
  obtain ⟨i, j, hi, hj, rfl⟩ := Nat.dvd_mul.mp (show d ∣ 2 * p from ⟨e, hde.symm⟩)
  rcases (Nat.dvd_prime Nat.prime_two).mp hi with rfl | rfl <;>
    rcases (Nat.dvd_prime hp).mp hj with h | h <;> subst j
  · simp [show e = 2 * p by simpa using hde]
  · simp [show e = 2 by simpa [mul_comm 2 p, hp.ne_zero] using hde]
  · simp [show e = p by simpa using hde]
  · simp [show e = 1 by simpa [hp.ne_zero] using hde]

end MetaMathlibExt
