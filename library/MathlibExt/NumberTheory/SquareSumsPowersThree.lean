/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import MathlibExt.NumberTheory.PrimePowAddOneEqSq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Squares that are sums of powers of three

## References

* M. Buosi, G. S. Ferreira and A. L. P. Porto, [*On the exponential Diophantine equation $p\cdot 3^x+p^y=z^2$ with $p$ a prime number*](https://arxiv.org/pdf/2308.10043v1#page=3),
  Theorem 1.1, p. 3.
-/

namespace Nat

private theorem ordered_three {a b z : ℕ} (hab : a ≤ b) (h : 3 ^ a + 3 ^ b = z ^ 2) :
    ∃ k : ℕ, a = 2 * k ∧ b = 2 * k + 1 ∧ z = 2 * 3 ^ k := by
  induction a using Nat.strong_induction_on generalizing b z with
  | ind a ih =>
    rcases a with _ | _ | a
    · have H := (MetaMathlibExt.prime_pow_add_one_eq_sq_iff Nat.prime_three b z).mp
        (by simpa [add_comm] using h)
      norm_num at H
      exact ⟨0, rfl, H.1, H.2⟩
    · have H := congrArg (Nat.cast : ℕ → ZMod 9) h
      push_cast at H
      by_cases hb : b = 1
      · subst b; exact ((show ∀ t : ZMod 9, 3 ^ 1 + 3 ^ 1 ≠ t ^ 2 by decide) z H).elim
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ b)
        rw [hk, pow_add, show (3 : ZMod 9) ^ 2 = 0 by decide, zero_mul, add_zero] at H
        exact ((show ∀ t : ZMod 9, 3 ^ 1 ≠ t ^ 2 by decide) z H).elim
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ b)
      have e : 9 * (3 ^ a + 3 ^ j) = z ^ 2 := by
        rw [hj, pow_add 3 2 j, pow_succ 3 (a + 1), pow_succ 3 a] at h
        nlinarith only [h]
      have hd : 3 ∣ z := Nat.prime_three.dvd_of_dvd_pow
        (show 3 ∣ z ^ 2 from ⟨3 * (3 ^ a + 3 ^ j), by rw [← e]; ring⟩)
      obtain ⟨w, rfl⟩ := hd
      have E : 3 ^ a + 3 ^ j = w ^ 2 := by nlinarith only [e]
      obtain ⟨k, ha, hb, hw⟩ := ih a (by omega) (by omega : a ≤ j) E
      exact ⟨k + 1, by omega, by omega, by rw [hw, pow_succ]; ring⟩

/-- **A square equal to $3\cdot3^x+3^y$.** The nonnegative integer triples $(x,y,z)$ satisfying
$3\cdot3^x+3^y=z^2$ are exactly $(2k,2k,2\cdot3^k)$ and $(2k+1,2k+3,2\cdot3^{k+1})$,
where $k$ ranges over the nonnegative integers.

Source: M. Buosi, G. S. Ferreira and A. L. P. Porto, [*On the exponential Diophantine equation $p\cdot 3^x+p^y=z^2$ with $p$ a prime number*](https://arxiv.org/pdf/2308.10043v1#page=3),
Theorem 1.1, p. 3. -/
public theorem three_mul_pow_add_three_pow_eq_sq_iff (x y z : ℕ) :
    3 * 3 ^ x + 3 ^ y = z ^ 2 ↔ ∃ k : ℕ,
      (x, y, z) = (2 * k, 2 * k, 2 * 3 ^ k) ∨
      (x, y, z) = (2 * k + 1, 2 * k + 3, 2 * 3 ^ (k + 1)) := by
  rw [← pow_succ']
  constructor
  · intro h
    rcases le_total y (x + 1) with H | H
    · obtain ⟨k, hk, hx, hz⟩ := ordered_three H (add_comm (3 ^ y) _ ▸ h)
      exact ⟨k, Or.inl (by simp only [Prod.mk.injEq]; omega)⟩
    · obtain ⟨k, hx, hy, hz⟩ := ordered_three H h
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact ⟨j, Or.inr (by simp only [Prod.mk.injEq]; omega)⟩
  · rintro ⟨k, H | H⟩ <;> simp only [Prod.mk.injEq] at H <;> obtain ⟨rfl, rfl, rfl⟩ := H
    · simp only [pow_mul', pow_succ]; ring
    · simp only [pow_mul', pow_succ]; ring

end Nat
