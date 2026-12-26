/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.HeckeRecursion
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.GeomSum

/-! Clients of the Hecke recursion, including an explicit failure of the recursion at coprime inputs. -/

open scoped ArithmeticFunction.sigma ArithmeticFunction.zeta BigOperators

namespace ArithmeticFunction

private noncomputable def sigmaWeight (k : ℕ) : ℕ →* ℂ :=
  (powMonoidHom k).comp (Nat.castRingHom ℂ).toMonoidHom

private lemma sigma_prime_pow_succ (k : ℕ) {q : ℕ} (hq : q.Prime) (e : ℕ) :
    (σ k : ArithmeticFunction ℂ) (q ^ (e + 1)) =
      1 + sigmaWeight k q * (σ k : ArithmeticFunction ℂ) (q ^ e) := by
  simp_rw [natCoe_apply, sigma_apply_prime_pow hq, Nat.cast_sum, Nat.cast_pow, Nat.mul_comm _ k, pow_mul]
  exact (geom_sum_succ (x := (q : ℂ) ^ k) (n := e + 1)).trans (add_comm _ _)

private lemma sigma_hecke_recursion (k q : ℕ) (hq : q.Prime) (n : ℕ) :
    (σ k : ArithmeticFunction ℂ) (q * n) = (σ k : ArithmeticFunction ℂ) q * (σ k : ArithmeticFunction ℂ) n -
      if q ∣ n then sigmaWeight k q * (σ k : ArithmeticFunction ℂ) (n / q) else 0 := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  obtain ⟨e, t, ht, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.ne_one
  have hqt := hq.coprime_iff_not_dvd.mpr ht
  have hσ := (isMultiplicative_sigma (k := k)).natCast (R := ℂ)
  rw [← mul_assoc q, ← pow_succ', hσ.map_mul_of_coprime (hqt.pow_left (e + 1)),
    hσ.map_mul_of_coprime (hqt.pow_left e)]
  cases e with
  | zero => simp [ht]
  | succ e =>
    have hd : q ∣ q ^ (e + 1) * t := dvd_mul_of_dvd_left (dvd_pow_self q (Nat.succ_ne_zero e)) t
    have hdiv : q ^ (e + 1) * t / q = q ^ e * t := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hq.pos]
    have hqval : (σ k : ArithmeticFunction ℂ) q = 1 + sigmaWeight k q := by
      simpa only [zero_add, pow_zero, pow_one, hσ.map_one, mul_one] using sigma_prime_pow_succ k hq 0
    rw [ite_eq_left hd, hdiv, hσ.map_mul_of_coprime (hqt.pow_left e), hqval,
      sigma_prime_pow_succ k hq (e + 1)]
    linear_combination - (σ k : ArithmeticFunction ℂ) t * sigma_prime_pow_succ k hq e

-- Arbitrary divisor powers, with genuinely shared divisors allowed.
private lemma sigma_product (k : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (σ k : ArithmeticFunction ℂ) m * (σ k : ArithmeticFunction ℂ) n =
      ∑ d ∈ (m.gcd n).divisors, (d : ℂ) ^ k * (σ k : ArithmeticFunction ℂ) (m * n / d ^ 2) :=
  apply_mul_apply_eq_sum_divisors_gcd_of_hecke_recursion (sigmaWeight k) (by simp) (sigma_hecke_recursion k) hm hn

example : (1092 : ℂ) =
    ∑ d ∈ (Nat.gcd 12 18).divisors, (d : ℂ) * (σ 1 : ArithmeticFunction ℂ) (12 * 18 / d ^ 2) := by
  have h12 : σ 1 12 = 28 := by decide
  have h18 : σ 1 18 = 39 := by decide
  simpa only [natCoe_apply, h12, h18, pow_one, Nat.cast_ofNat, show (28 : ℂ) * 39 = 1092 by norm_num] using
    sigma_product 1 (m := 12) (n := 18) (by decide) (by decide)

example (k n : ℕ) (hn : 0 < n) :
    (σ k : ArithmeticFunction ℂ) n =
      ∑ d ∈ (Nat.gcd 1 n).divisors, (d : ℂ) ^ k * (σ k : ArithmeticFunction ℂ) (1 * n / d ^ 2) := by
  simpa only [natCoe_apply, sigma_one, Nat.cast_one, one_mul] using sigma_product k (m := 1) (by decide) hn

-- The zeta sequence with zero correction factors provides a separate small client.
example :
    ((ζ : ArithmeticFunction ℂ) (2 * 3) = (ζ : ArithmeticFunction ℂ) 2 * (ζ : ArithmeticFunction ℂ) 3) ∧
    ((ζ : ArithmeticFunction ℂ) (6 * 5) = (ζ : ArithmeticFunction ℂ) 6 * (ζ : ArithmeticFunction ℂ) 5) ∧
    ((ζ : ArithmeticFunction ℂ) (0 * 1) = (ζ : ArithmeticFunction ℂ) 0 * (ζ : ArithmeticFunction ℂ) 1) := by
  have hζ : (ζ : ArithmeticFunction ℂ).IsMultiplicative := by
    apply isMultiplicative_of_hecke_recursion (D := fun _ ↦ 0)
    · simp
    · intro q hq n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [hq.ne_zero, hn]
  exact ⟨hζ.map_mul_of_coprime (by decide), hζ.map_mul_of_coprime (by decide), hζ.map_mul_of_coprime (by decide)⟩

private noncomputable def badSequence : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if n = 1 ∨ n = 6 then 1 else 0, by simp⟩

example : badSequence 1 = 1 := by simp [badSequence]

example (D : ℕ → ℂ) :
    ¬ (∀ q : ℕ, q.Prime → ∀ n : ℕ,
      badSequence (q * n) = badSequence q * badSequence n -
        if q ∣ n then D q * badSequence (n / q) else 0) := by
  intro h
  have h23 := h 2 Nat.prime_two 3
  norm_num [badSequence, show ¬ (2 : ℕ) ∣ 3 by decide] at h23

example : ¬ badSequence.IsMultiplicative := by
  intro h
  have h23 := h.map_mul_of_coprime (m := 2) (n := 3) (by decide)
  norm_num [badSequence] at h23

end ArithmeticFunction
