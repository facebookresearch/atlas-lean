/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Kloosterman.UnitEstimate
public import MathlibExt.NumberTheory.Kloosterman.Reduction
import Mathlib.Tactic.GCongr

/-!
# Complete Kloosterman sums at prime powers

For an injective complex additive character modulo a power of a prime `p`, the
trivial bound suffices when the inverse coefficient vanishes modulo that power.
For modulus `p^(d + 1)` with `d ≥ 1`, dividing both natural coefficients by a
common factor `p` and lowering the modulus to `p^d` removes a factor `p` from
both the sum and the product of the square roots of the modulus and the gcd
of the modulus with the inverse coefficient.
-/

namespace MetaMathlibExt.Kloosterman

/-- At a power of a prime, a complete sum with an injective complex additive character
and natural coefficients is bounded by the divisor count times the square roots
of the modulus and its gcd with the inverse coefficient. This includes exponent zero. -/
public theorem norm_complete_prime_pow {p : ℕ} [Fact p.Prime] (d : ℕ)
    (ψ : AddChar (ZMod (p ^ d)) ℂ) (hψ : Function.Injective ψ) (a b : ℕ) :
    ‖complete ψ a b‖ ≤ ((d : ℝ) + 1) * Real.sqrt ((p : ℝ) ^ d) *
      Real.sqrt (Nat.gcd (p ^ d) b) := by
  have hp : p.Prime := Fact.out
  induction d generalizing a b with
  | zero =>
    refine (norm_complete_le_card ψ a b).trans ?_
    simp
  | succ d ih =>
    by_cases hz : p ^ (d + 1) ∣ b
    · refine (norm_complete_le_card ψ a b).trans ?_
      rw [Nat.gcd_eq_left hz, Nat.cast_pow, mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
      exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    by_cases hab : p ∣ a ∧ p ∣ b
    · obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := hab
      have : NeZero d := ⟨fun e ↦ hz (by rw [e, zero_add, pow_one]; exact dvd_mul_right _ _)⟩
      obtain ⟨χ, hχ, he⟩ := complete_reduce ψ hψ u v
      rw [he, norm_mul, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left (ih χ hχ u v) (Nat.cast_nonneg p)).trans ?_
      rw [pow_succ' p d, Nat.gcd_mul_left, Nat.cast_mul, pow_succ' (p : ℝ),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg p)]
      calc
        _ ≤ p * (((d.succ : ℝ) + 1) * Real.sqrt ((p : ℝ) ^ d) *
            Real.sqrt (Nat.gcd (p ^ d) v)) := by gcongr; omega
        _ = _ := by
          conv_lhs => lhs; rw [← Real.sq_sqrt (Nat.cast_nonneg p)]
          ring
    have hu : IsUnit (a : ZMod (p ^ (d + 1))) ∨ IsUnit (b : ZMod (p ^ (d + 1))) := by
      simp only [ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos d)]
      exact not_and_or.mp hab
    have hs : 1 ≤ Real.sqrt (Nat.gcd (p ^ (d + 1)) b) := by
      rw [Real.one_le_sqrt]
      exact_mod_cast Nat.gcd_pos_of_pos_left b (pow_pos hp.pos (d + 1))
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hs)
    rcases hu with ha | hb
    · rw [complete_swap]
      exact norm_complete_unit ψ hψ b a ha
    · exact norm_complete_unit ψ hψ a b hb

end MetaMathlibExt.Kloosterman
