/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceEisensteinTwistCardPoints

open NumberField

namespace MetaMathlibExt

section

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    (ζ : 𝓞 K) (hζ : IsPrimitiveRoot ζ 3) (lam : 𝓞 K)
    (hlam : (3 : 𝓞 K) ∣ lam - 1) (ℓ : ℕ) (hℓ : ℓ.Prime) (hN : Algebra.norm ℤ lam = ℓ)

-- A split prime whose cubic residue symbol is the square of the chosen primitive root.
example (μ : 𝓞 K) (p : ℕ) (hμ : (3 : 𝓞 K) ∣ μ - 1) (hp : p.Prime)
    (hpN : Algebra.norm ℤ μ = p) (hne : μ ≠ lam)
    (hs : lam ∣ μ ^ ((ℓ - 1) / 3) - ζ ^ 2) :
    (Nat.card {xy : (𝓞 K ⧸ Ideal.span {μ}) × (𝓞 K ⧸ Ideal.span {μ}) //
      xy.2 ^ 2 + Ideal.Quotient.mk _ lam * xy.2 = xy.1 ^ 3} : ℤ) + 1 =
      p + 1 - Algebra.trace ℤ (𝓞 K) (ζ * μ) := by
  have hpow : (ζ ^ 2) ^ 2 = ζ := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by decide, pow_succ, hζ.pow_eq_one, one_mul]
  simpa only [hpow] using
    (eisensteinTwist_card_points K ζ hζ lam hlam ℓ hℓ hN).1 μ p hμ hp hpN hne (ζ ^ 2) (by simp) hs

-- The inert prime above two tests the formula in characteristic two.
example (hs : lam ∣ (2 : 𝓞 K) ^ ((ℓ - 1) / 3) - ζ) :
    (Nat.card {xy : (𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}) × (𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}) //
      xy.2 ^ 2 + Ideal.Quotient.mk _ lam * xy.2 = xy.1 ^ 3} : ℤ) + 1 =
      5 + 2 * Algebra.trace ℤ (𝓞 K) ζ := by
  have h := (eisensteinTwist_card_points K ζ hζ lam hlam ℓ hℓ hN).2 2 (by decide) (by decide) ζ
    (by simp) hs
  norm_num at h
  exact h


-- Split primes of the same norm give the untwisted trace formula.
example (μ : 𝓞 K) (hμ : (3 : 𝓞 K) ∣ μ - 1) (hpN : Algebra.norm ℤ μ = ℓ) (hne : μ ≠ lam)
    (hs : lam ∣ μ ^ ((ℓ - 1) / 3) - 1) :
    (Nat.card {xy : (𝓞 K ⧸ Ideal.span {μ}) × (𝓞 K ⧸ Ideal.span {μ}) //
      xy.2 ^ 2 + Ideal.Quotient.mk _ lam * xy.2 = xy.1 ^ 3} : ℤ) + 1 =
      ℓ + 1 - Algebra.trace ℤ (𝓞 K) μ := by
  simpa only [one_pow, one_mul] using
    (eisensteinTwist_card_points K ζ hζ lam hlam ℓ hℓ hN).1 μ ℓ hμ hℓ hpN hne 1 (by simp) hs

-- The inert prime above five gives a count over the field of order twenty-five.
example (hs : lam ∣ (5 : 𝓞 K) ^ ((ℓ - 1) / 3) - ζ ^ 2) :
    (Nat.card {xy : (𝓞 K ⧸ Ideal.span {(5 : 𝓞 K)}) × (𝓞 K ⧸ Ideal.span {(5 : 𝓞 K)}) //
      xy.2 ^ 2 + Ideal.Quotient.mk _ lam * xy.2 = xy.1 ^ 3} : ℤ) + 1 =
      26 + 5 * Algebra.trace ℤ (𝓞 K) (ζ ^ 2) := by
  have h := (eisensteinTwist_card_points K ζ hζ lam hlam ℓ hℓ hN).2 5 (by decide) (by decide)
    (ζ ^ 2) (by simp) hs
  norm_num at h
  exact h

end

end MetaMathlibExt
