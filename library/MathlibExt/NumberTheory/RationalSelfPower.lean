/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Rational self-powers of positive rational numbers

## References

* S. Chow and B. Wei, [*Rationality and power*](https://arxiv.org/pdf/1409.3790v1#page=1),
  §1, p. 1, paragraph before (1.1).
-/

namespace Rat

/-- **Rational self-powers.** For a positive rational number $x$, the real number $x^x$ is
rational if and only if $x$ is an integer.

Source: S. Chow and B. Wei, [*Rationality and power*](https://arxiv.org/pdf/1409.3790v1#page=1),
§1, p. 1, paragraph preceding (1.1). -/
public theorem rpow_self_mem_rat_iff {x : ℚ} (hx : 0 < x) :
    (∃ y : ℚ, (x : ℝ) ^ (x : ℝ) = (y : ℝ)) ↔ x.den = 1 := by
  have ha := Rat.num_pos.mpr hx
  have hcast : (x.num.natAbs : ℝ) = (x.num : ℝ) :=
    (Int.cast_natCast x.num.natAbs).symm.trans
      (congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg ha.le))
  constructor
  · rintro ⟨y, hy⟩
    have hmul : (x : ℝ) * x.den = x.num.natAbs := by
      rw [hcast]; exact_mod_cast x.mul_den_eq_num
    have he : (x : ℝ) ^ x.num.natAbs = (y : ℝ) ^ x.den := by
      rw [← Real.rpow_natCast, ← hmul, Real.rpow_mul (by exact_mod_cast hx.le), hy,
        Real.rpow_natCast]
    have eq : x ^ x.num.natAbs = y ^ x.den := by exact_mod_cast he
    have H := congrArg Rat.den eq
    simp only [Rat.den_pow] at H
    obtain ⟨c, hc, _⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow x.reduced H
    by_contra hn
    have h₂ : 1 < c := by
      by_contra! hc₁
      have := pow_le_one₀ (n := x.den) (Nat.zero_le c) hc₁
      have := x.den_pos
      omega
    exact (Nat.lt_pow_self (n := x.den) h₂).ne hc
  · intro h
    have e : (x : ℝ) = x.num.natAbs := by rw [hcast]; exact_mod_cast (x.den_eq_one_iff.mp h).symm
    exact ⟨x ^ x.num.natAbs, by nth_rw 2 [e]; rw [Real.rpow_natCast]; norm_cast⟩

end Rat
