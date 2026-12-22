/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadraticGaussianQuadPrimeNormPowLtQuadPrimorialNorm
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# Tests for explicit Gaussian primorial thresholds

Each of the seven thresholds is used at its first index, all seven exponents are used at every
index `n ≥ 7`, and the thresholds are instantiated for `ℚ(i) = CyclotomicField 4 ℚ`, including an
index far into the tail.
-/

open NumberField MetaMathlibExt

example {K : Type*} [Field K] [NumberField K] (hK : discr K = -4) :
    quadPrimeNorm K 4 ^ 2 < quadPrimorialNorm K 3 :=
  gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (1, 3) (by simp) 3 le_rfl

example {K : Type*} [Field K] [NumberField K] (hK : discr K = -4) :
    quadPrimeNorm K 5 ^ 3 < quadPrimorialNorm K 4 :=
  gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (2, 4) (by simp) 4 le_rfl

example {K : Type*} [Field K] [NumberField K] (hK : discr K = -4) :
    quadPrimeNorm K 6 ^ 4 < quadPrimorialNorm K 5 :=
  gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (3, 5) (by simp) 5 le_rfl

example {K : Type*} [Field K] [NumberField K] (hK : discr K = -4) :
    quadPrimeNorm K 6 ^ 5 < quadPrimorialNorm K 5 :=
  gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (4, 5) (by simp) 5 le_rfl

example {K : Type*} [Field K] [NumberField K] (hK : discr K = -4) :
    quadPrimeNorm K 7 ^ 6 < quadPrimorialNorm K 6 :=
  gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (5, 6) (by simp) 6 le_rfl

example {K : Type*} [Field K] [NumberField K] (hK : discr K = -4) :
    quadPrimeNorm K 8 ^ 7 < quadPrimorialNorm K 7 :=
  gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (6, 7) (by simp) 7 le_rfl

example {K : Type*} [Field K] [NumberField K] (hK : discr K = -4) :
    quadPrimeNorm K 8 ^ 8 < quadPrimorialNorm K 7 :=
  gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (7, 7) (by simp) 7 le_rfl

/-- For `n ≥ 7` all seven exponents `ℓ + 1 = 2, …, 8` are available. -/
example {K : Type*} [Field K] [NumberField K] (hK : discr K = -4) (n : ℕ) (hn : 7 ≤ n) :
    ∀ ℓ ∈ [1, 2, 3, 4, 5, 6, 7],
      quadPrimeNorm K (n + 1) ^ (ℓ + 1) < quadPrimorialNorm K n := by
  intro ℓ hℓ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (1, 3) (by simp) n (by omega)
  · exact gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (2, 4) (by simp) n (by omega)
  · exact gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (3, 5) (by simp) n (by omega)
  · exact gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (4, 5) (by simp) n (by omega)
  · exact gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (5, 6) (by simp) n (by omega)
  · exact gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (6, 7) (by simp) n (by omega)
  · exact gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (7, 7) (by simp) n (by omega)

/-- The field `ℚ(i) = CyclotomicField 4 ℚ` has discriminant `-4`. -/
lemma discr_cyclotomicField_four : discr (CyclotomicField 4 ℚ) = -4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {(2 : ℕ) ^ (1 + 1)} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension (n := 4) (K := ℚ)
  simpa using IsCyclotomicExtension.Rat.discr_prime_pow_succ 2 1 (CyclotomicField 4 ℚ)

/-- All seven thresholds for `ℚ(i)` at their first indices. -/
example :
    quadPrimeNorm (CyclotomicField 4 ℚ) 4 ^ 2 < quadPrimorialNorm (CyclotomicField 4 ℚ) 3 ∧
    quadPrimeNorm (CyclotomicField 4 ℚ) 5 ^ 3 < quadPrimorialNorm (CyclotomicField 4 ℚ) 4 ∧
    quadPrimeNorm (CyclotomicField 4 ℚ) 6 ^ 4 < quadPrimorialNorm (CyclotomicField 4 ℚ) 5 ∧
    quadPrimeNorm (CyclotomicField 4 ℚ) 6 ^ 5 < quadPrimorialNorm (CyclotomicField 4 ℚ) 5 ∧
    quadPrimeNorm (CyclotomicField 4 ℚ) 7 ^ 6 < quadPrimorialNorm (CyclotomicField 4 ℚ) 6 ∧
    quadPrimeNorm (CyclotomicField 4 ℚ) 8 ^ 7 < quadPrimorialNorm (CyclotomicField 4 ℚ) 7 ∧
    quadPrimeNorm (CyclotomicField 4 ℚ) 8 ^ 8 < quadPrimorialNorm (CyclotomicField 4 ℚ) 7 := by
  have hK := discr_cyclotomicField_four
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (1, 3) (by simp) 3 le_rfl
  · exact gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (2, 4) (by simp) 4 le_rfl
  · exact gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (3, 5) (by simp) 5 le_rfl
  · exact gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (4, 5) (by simp) 5 le_rfl
  · exact gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (5, 6) (by simp) 6 le_rfl
  · exact gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (6, 7) (by simp) 7 le_rfl
  · exact gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm hK (7, 7) (by simp) 7 le_rfl

/-- Far in the tail for `ℚ(i)`: the eighth power of `N(π_101)` is below `N(π_100#)`. -/
example :
    quadPrimeNorm (CyclotomicField 4 ℚ) 101 ^ 8 < quadPrimorialNorm (CyclotomicField 4 ℚ) 100 :=
  gaussian_quadPrimeNorm_pow_lt_quadPrimorialNorm discr_cyclotomicField_four (7, 7) (by simp)
    100 (by norm_num)
