/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HybridPrimeDivisorBoundsMemLineProblemOfGeneralPrimeSieve
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the general prime sieve for the line problem

We apply `MetaMathlibExt.mem_lineProblem_of_general_prime_sieve` to quadratic extensions of the
field with `331` elements, with `S = {5, 11}` and `T = {83}`, and to cubic extensions of the field
with `167` elements, with `S = ∅` and `T = {28057}`. In both cases every generator `θ` of the
extension has a translate `a + θ` by the base field that generates the multiplicative group. For
`331`, moving `83` from `T` into `S` breaks the threshold.
-/

namespace MathlibExtTest.NumberTheory.HybridPrimeDivisorBoundsMemLineProblemOfGeneralPrimeSieve

open MetaMathlibExt

local instance prime331 : Fact (Nat.Prime 331) := ⟨by norm_num⟩

local instance prime167 : Fact (Nat.Prime 167) := ⟨by norm_num⟩

-- A generator of an extension of degree other than one is nonzero.
private lemma ne_zero_of_adjoin_eq_top {K L : Type} [Field K] [Field L] [Algebra K L] {θ : L}
    (hθ : IntermediateField.adjoin K {θ} = ⊤) (hL : Module.finrank K L ≠ 1) : θ ≠ 0 := by
  rintro rfl
  have he := (IntermediateField.finrank_adjoin_simple_eq_one_iff (F := K)
    (α := (0 : L))).mpr (zero_mem _)
  rw [hθ, IntermediateField.finrank_top'] at he
  exact hL he

private lemma primeFactors_331 : (331 ^ 2 - 1 : ℕ).primeFactors = {2, 3, 5, 11, 83} := by
  rw [show (331 ^ 2 - 1 : ℕ) = 2 ^ 3 * 3 * 5 * 11 * 83 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_pow _ (by norm_num),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors, Nat.prime_five.primeFactors,
    (by norm_num : Nat.Prime 11).primeFactors, (by norm_num : Nat.Prime 83).primeFactors]
  decide

private lemma primeFactors_167 : (167 ^ 3 - 1 : ℕ).primeFactors = {2, 83, 28057} := by
  rw [show (167 ^ 3 - 1 : ℕ) = 2 * 83 * 28057 by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.prime_two.primeFactors,
    (by norm_num : Nat.Prime 83).primeFactors, (by norm_num : Nat.Prime 28057).primeFactors]
  decide

/-- Over the field with `331` elements, `331 ^ 2 - 1 = 2 ^ 3 · 3 · 5 · 11 · 83`. We sieve by
`S = {5, 11}`, treat `T = {83}` by the union bound and keep the core `{2, 3}`, so `μ = 1/3` and
the threshold is about `314.2 < 331`. Then every generator `θ` of a quadratic extension has a
translate `a + θ` that generates the multiplicative group. -/
example (L : Type) [Field L] [Fintype L] [Algebra (ZMod 331) L]
    (hL : Module.finrank (ZMod 331) L = 2) (θ : L)
    (hθ : IntermediateField.adjoin (ZMod 331) {θ} = ⊤) :
    ∃ a : ZMod 331, IsPrimitiveRoot (algebraMap (ZMod 331) L a + θ) (Fintype.card L - 1) := by
  have hU : ({2, 3, 5, 11, 83} : Finset ℕ) \ ({5, 11} ∪ {83}) = {2, 3} := by decide
  have ht : Nat.totient 6 = 2 := by decide
  have h := mem_lineProblem_of_general_prime_sieve (q := 331) (n := 2) {5, 11} {83}
    (by rw [primeFactors_331]; decide) (by rw [primeFactors_331]; decide) (by decide)
    (by rw [primeFactors_331, hU]; norm_num [Finset.sum_insert, ht])
    (by rw [primeFactors_331, hU]; norm_num [Finset.sum_insert, ht])
    (ZMod 331) L (ZMod.card _) hL θ 1 (ne_zero_of_adjoin_eq_top hθ (by rw [hL]; decide))
    one_ne_zero (by rwa [div_one])
  simpa only [mul_one] using h

/-- For `q = 331` and `n = 2`, moving `83` from `T` to `S` (`S = {5, 11, 83}`, `T = ∅`) raises the
threshold of `MetaMathlibExt.mem_lineProblem_of_general_prime_sieve` above `331`, so `hbound`
fails for that split. -/
example : ¬ (((2 : ℕ) : ℚ) - 1) ^ 2 *
    ((2 ^ ((331 ^ 2 - 1 : ℕ).primeFactors.card - ({5, 11, 83} : Finset ℕ).card -
          (∅ : Finset ℕ).card) *
        (((∏ ρ ∈ (331 ^ 2 - 1 : ℕ).primeFactors \ ({5, 11, 83} ∪ ∅), ρ).totient : ℚ) /
          (∏ ρ ∈ (331 ^ 2 - 1 : ℕ).primeFactors \ ({5, 11, 83} ∪ ∅), ρ : ℕ)) *
        ((({5, 11, 83} : Finset ℕ).card : ℚ) - 1 +
          2 * (1 - ∑ ρ ∈ ({5, 11, 83} : Finset ℕ), (1 : ℚ) / ρ)) -
      (1 - ∑ ρ ∈ ({5, 11, 83} : Finset ℕ), (1 : ℚ) / ρ) *
        (((∏ ρ ∈ (331 ^ 2 - 1 : ℕ).primeFactors \ ({5, 11, 83} ∪ ∅), ρ).totient : ℚ) /
          (∏ ρ ∈ (331 ^ 2 - 1 : ℕ).primeFactors \ ({5, 11, 83} ∪ ∅), ρ : ℕ)) +
      (∅ : Finset ℕ).card - ∑ l ∈ (∅ : Finset ℕ), (1 : ℚ) / l) /
    ((1 - ∑ ρ ∈ ({5, 11, 83} : Finset ℕ), (1 : ℚ) / ρ) *
        (((∏ ρ ∈ (331 ^ 2 - 1 : ℕ).primeFactors \ ({5, 11, 83} ∪ ∅), ρ).totient : ℚ) /
          (∏ ρ ∈ (331 ^ 2 - 1 : ℕ).primeFactors \ ({5, 11, 83} ∪ ∅), ρ : ℕ)) -
      ∑ l ∈ (∅ : Finset ℕ), (1 : ℚ) / l)) ^ 2 < ((331 : ℕ) : ℚ) := by
  have hU : ({2, 3, 5, 11, 83} : Finset ℕ) \ ({5, 11, 83} ∪ ∅) = {2, 3} := by decide
  have ht : Nat.totient 6 = 2 := by decide
  rw [primeFactors_331, hU]
  norm_num [Finset.sum_insert, ht]

/-- Over the field with `167` elements, `167 ^ 3 - 1 = 2 · 83 · 28057`. With no sieving primes,
`T = {28057}` and the core `{2, 83}`, so `μ = 41/83`, the threshold is about `101.0 < 167`. Then
every generator `θ` of a cubic extension has a translate `a + θ` that generates the multiplicative
group. -/
example (L : Type) [Field L] [Fintype L] [Algebra (ZMod 167) L]
    (hL : Module.finrank (ZMod 167) L = 3) (θ : L)
    (hθ : IntermediateField.adjoin (ZMod 167) {θ} = ⊤) :
    ∃ a : ZMod 167, IsPrimitiveRoot (algebraMap (ZMod 167) L a + θ) (Fintype.card L - 1) := by
  have hU : ({2, 83, 28057} : Finset ℕ) \ (∅ ∪ {28057}) = {2, 83} := by decide
  have ht : Nat.totient 166 = 82 := by decide
  have h := mem_lineProblem_of_general_prime_sieve (q := 167) (n := 3) ∅ {28057}
    (Finset.empty_subset _) (by rw [primeFactors_167]; decide) (Finset.disjoint_empty_left _)
    (by rw [primeFactors_167, hU]; norm_num [ht])
    (by rw [primeFactors_167, hU]; norm_num [ht])
    (ZMod 167) L (ZMod.card _) hL θ 1 (ne_zero_of_adjoin_eq_top hθ (by rw [hL]; decide))
    one_ne_zero (by rwa [div_one])
  simpa only [mul_one] using h

end MathlibExtTest.NumberTheory.HybridPrimeDivisorBoundsMemLineProblemOfGeneralPrimeSieve
