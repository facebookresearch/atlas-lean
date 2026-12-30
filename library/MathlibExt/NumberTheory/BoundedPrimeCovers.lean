/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Bounded prime covers of exponential sequences

## References

* Keith Conrad, [*Patterns in primes*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/prime-patterns-1.pdf#page=9),
  November 2026 version, §4, Theorem 4.6, pp. 9–10.
-/

private theorem transfer_mod_prime {a b p n m : ℕ} (hp : p.Prime) (hab : a.Coprime b)
    (hn : 0 < n) (hm : 0 < m) (hd : p - 1 ∣ m + n) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ((p : ℤ) ∣ b * (a : ℤ) ^ m - s) ↔ (p : ℤ) ∣ (a : ℤ) ^ n - s * b := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp only [sub_eq_zero]
  have hs₂ : (s : ZMod p) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  by_cases ha : (a : ZMod p) = 0
  · have hb : (b : ZMod p) ≠ 0 := fun h ↦ hp.ne_one <| Nat.dvd_one.mp <| hab.gcd_eq_one ▸
      Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).mp ha) ((ZMod.natCast_eq_zero_iff b p).mp h)
    have hs₀ : (s : ZMod p) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    simp [ha, zero_pow hn.ne', zero_pow hm.ne', hs₀.symm, (mul_ne_zero hs₀ hb).symm]
  · have hmn : (a : ZMod p) ^ m * (a : ZMod p) ^ n = 1 := by
      rw [← pow_add]
      exact orderOf_dvd_iff_pow_eq_one.mp ((ZMod.orderOf_dvd_card_sub_one ha).trans hd)
    constructor
    · intro he
      calc (a : ZMod p) ^ n = (s : ZMod p) * (s * a ^ n) := by rw [← mul_assoc, ← sq, hs₂, one_mul]
        _ = _ := by nth_rw 2 [← he]; rw [mul_assoc _ _ (_ ^ n), hmn, mul_one]
    · intro he
      calc (b : ZMod p) * a ^ m = (s : ZMod p) * (a ^ n * a ^ m) := by
              rw [he]; linear_combination -((b : ZMod p) * a ^ m) * hs₂
        _ = _ := by rw [mul_comm (_ ^ n) _, hmn, mul_one]

/-- **A bounded prime cover for two exponential sequences.** Let $a \in \mathbb{N}$ and $b > 1$
be coprime natural numbers, and choose $s \in \{1, -1\}$. Every $ba^n-s$, $n\ge1$, has an odd
prime divisor below $b$ if
and only if every $a^n-sb$, $n\ge1$, has an odd prime divisor below $b$. Divisibility is over
the integers, including when a term is negative.

Conrad's Theorem 4.6 assumes $a > 1$; the statement for all natural numbers $a$ coprime to $b$
is proved here.

Source: Keith Conrad, [*Patterns in primes*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/prime-patterns-1.pdf#page=9),
§4, Theorem 4.6, pp. 9–10. -/
public theorem Nat.bounded_prime_cover_mul_pow_iff {a b : ℕ} (hb : 1 < b)
    (hab : a.Coprime b) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∀ n : ℕ, 0 < n → ∃ p : ℕ, p.Prime ∧ Odd p ∧ p < b ∧ (p : ℤ) ∣ b * (a : ℤ) ^ n - s) ↔
    (∀ n : ℕ, 0 < n → ∃ p : ℕ, p.Prime ∧ Odd p ∧ p < b ∧ (p : ℤ) ∣ (a : ℤ) ^ n - s * b) := by
  have hfac : 2 ≤ b.factorial := (show 2 ≤ (2 : ℕ).factorial by decide).trans (Nat.factorial_le hb)
  have choose (n : ℕ) (hn : 0 < n) : ∃ m : ℕ, 0 < m ∧
      ∀ p : ℕ, p.Prime → p < b → p - 1 ∣ m + n := by
    refine ⟨(b.factorial - 1) * n, Nat.mul_pos (by omega) hn, fun p hp hpb ↦ ?_⟩
    have h : (b.factorial - 1) * n + n = b.factorial * n := by
      rw [← Nat.succ_mul]; congr 1; omega
    rw [h]
    exact dvd_mul_of_dvd_left (Nat.dvd_factorial (by have := hp.two_le; omega) (by omega)) _
  constructor <;> intro h n hn <;> obtain ⟨m, hm, hmn⟩ := choose n hn <;>
    obtain ⟨p, hp, ho, hpb, H⟩ := h m hm <;> refine ⟨p, hp, ho, hpb, ?_⟩
  · exact (transfer_mod_prime hp hab hn hm (hmn p hp hpb) hs).mp H
  · exact (transfer_mod_prime hp hab hm hn (Nat.add_comm m n ▸ hmn p hp hpb) hs).mpr H
