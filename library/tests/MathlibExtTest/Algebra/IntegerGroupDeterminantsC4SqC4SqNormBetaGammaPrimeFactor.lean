/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqC4SqNormBetaGammaPrimeFactor

/-!
# Tests for a prime factor `p ≡ −3 mod 8` of `ββ̄γγ̄` in the even case for `C₄ × C₄`
-/

namespace MathlibExtTest.Algebra.IntegerGroupDeterminantsC4SqC4SqNormBetaGammaPrimeFactor

@[expose] public section

open MetaMathlibExt

/-- Corollary: under the hypotheses of the theorem, the odd part of `ββ̄γγ̄` is not `1`. -/
theorem norm_beta_gamma_ne_two_pow_four (a : Fin 4 × Fin 4 → ℤ)
    (h₀ : c4SqB a 0 + c4SqB a 2 ≡ 0 [ZMOD 2]) (h₁ : c4SqB a 1 + c4SqB a 3 ≡ 0 [ZMOD 2])
    (hN : ∃ t, Zsqrtd.norm (c4SqBeta a) * Zsqrtd.norm (c4SqGamma a) = 2 ^ 4 * (2 * t + 1))
    (hQ : c4SqB a 0 * c4SqB a 2 + c4SqB a 1 * c4SqB a 3 +
      c4SqC a 0 * c4SqC a 2 + c4SqC a 1 * c4SqC a 3 ≡ 2 [ZMOD 4]) :
    Zsqrtd.norm (c4SqBeta a) * Zsqrtd.norm (c4SqGamma a) ≠ 2 ^ 4 := by
  obtain ⟨p, hp, m, hm⟩ := c4Sq_norm_beta_gamma_prime_factor a h₀ h₁ hN hQ
  intro h
  have h1 : p * (2 * m + 1) = 1 := by
    rw [h, mul_assoc] at hm
    omega
  exact hp.2.1.not_isUnit (IsUnit.of_mul_eq_one _ h1)

/-- Here `b = (1, 2, 1, 4)` and `c = (1, 0, 1, 0)`, so `b₀ + b₂ = 2` and `b₁ + b₃ = 6` are even,
the cross-term sum is `1 + 8 + 1 + 0 = 10 ≡ 2 (mod 4)`, and
`ββ̄γγ̄ = 4 · 180 = 2⁴ · 5 · 9`. -/
def a₁ : Fin 4 × Fin 4 → ℤ := fun x =>
  ![![0, 0, 1, 0], ![1, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 2, 1]] x.1 x.2

-- The values stated in the docstring of `a₁`.
example : c4SqB a₁ = ![1, 2, 1, 4] ∧ c4SqC a₁ = ![1, 0, 1, 0] ∧
    c4SqB a₁ 0 * c4SqB a₁ 2 + c4SqB a₁ 1 * c4SqB a₁ 3 +
      c4SqC a₁ 0 * c4SqC a₁ 2 + c4SqC a₁ 1 * c4SqC a₁ 3 = 10 ∧
    Zsqrtd.norm (c4SqBeta a₁) = 4 ∧ Zsqrtd.norm (c4SqGamma a₁) = 180 := by
  decide

example : ∃ p ∈ primesFiveModEight, ∃ m : ℤ,
    Zsqrtd.norm (c4SqBeta a₁) * Zsqrtd.norm (c4SqGamma a₁) = 2 ^ 4 * p * (2 * m + 1) :=
  c4Sq_norm_beta_gamma_prime_factor a₁ (by decide) (by decide) ⟨22, by decide⟩ (by decide)

-- The prime factor is `5`, with the composite cofactor `9 = 2 · 4 + 1`.
example : Zsqrtd.norm (c4SqBeta a₁) * Zsqrtd.norm (c4SqGamma a₁) = 2 ^ 4 * 5 * (2 * 4 + 1) := by
  decide

-- The corollary applies: the norm product is not `2⁴`.
example : Zsqrtd.norm (c4SqBeta a₁) * Zsqrtd.norm (c4SqGamma a₁) ≠ 2 ^ 4 :=
  norm_beta_gamma_ne_two_pow_four a₁ (by decide) (by decide) ⟨22, by decide⟩ (by decide)

/-- Here the parity hypotheses hold and `ββ̄γγ̄ = 36 · 4 = 2⁴ · 9`, but the cross-term sum is `0`
modulo `4`; the conclusion fails, since `9 = 3 · 3` has no prime factor `p ≡ −3 (mod 8)`. -/
def a₂ : Fin 4 × Fin 4 → ℤ := fun x =>
  ![![0, 0, 1, 1], ![0, 0, 0, 0], ![-1, 0, 0, 1], ![1, 1, 0, 0]] x.1 x.2

example : c4SqB a₂ 0 + c4SqB a₂ 2 ≡ 0 [ZMOD 2] ∧ c4SqB a₂ 1 + c4SqB a₂ 3 ≡ 0 [ZMOD 2] ∧
    Zsqrtd.norm (c4SqBeta a₂) * Zsqrtd.norm (c4SqGamma a₂) = 2 ^ 4 * (2 * 4 + 1) ∧
    ¬ c4SqB a₂ 0 * c4SqB a₂ 2 + c4SqB a₂ 1 * c4SqB a₂ 3 +
      c4SqC a₂ 0 * c4SqC a₂ 2 + c4SqC a₂ 1 * c4SqC a₂ 3 ≡ 2 [ZMOD 4] ∧
    ¬ ∃ p ∈ primesFiveModEight, ∃ m : ℤ,
      Zsqrtd.norm (c4SqBeta a₂) * Zsqrtd.norm (c4SqGamma a₂) = 2 ^ 4 * p * (2 * m + 1) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨p, ⟨hp0, -, hp5⟩, m, hm⟩
  have h9 : p * (2 * m + 1) = 9 := by
    have h : Zsqrtd.norm (c4SqBeta a₂) * Zsqrtd.norm (c4SqGamma a₂) = 144 := by decide
    rw [h, mul_assoc] at hm
    omega
  have hle : p ≤ 9 := Int.le_of_dvd (by norm_num) ⟨_, h9.symm⟩
  obtain rfl : p = 5 := by omega
  omega

/-- Here the parity hypotheses hold and `ββ̄γγ̄ = 2⁴`, so by the corollary the cross-term sum is
not `2` modulo `4`. -/
def a₃ : Fin 4 × Fin 4 → ℤ := fun x =>
  ![![1, 1, 1, 1], ![1, 0, 2, 0], ![0, 0, 0, 0], ![0, 1, 0, 2]] x.1 x.2

example : ¬ c4SqB a₃ 0 * c4SqB a₃ 2 + c4SqB a₃ 1 * c4SqB a₃ 3 +
    c4SqC a₃ 0 * c4SqC a₃ 2 + c4SqC a₃ 1 * c4SqC a₃ 3 ≡ 2 [ZMOD 4] := fun hQ =>
  norm_beta_gamma_ne_two_pow_four a₃ (by decide) (by decide) ⟨0, by decide⟩ hQ (by decide)

end

end MathlibExtTest.Algebra.IntegerGroupDeterminantsC4SqC4SqNormBetaGammaPrimeFactor
