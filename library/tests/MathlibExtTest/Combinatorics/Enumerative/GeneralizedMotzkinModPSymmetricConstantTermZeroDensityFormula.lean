/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPSymmetricConstantTermZeroDensityFormula
import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinZeroDigitPrimeMinusTwo

/-!
# Tests for the density of zeros of shifted central trinomial combinations

The examples apply the density theorem to a consecutive difference modulo five and to combinations
with densities one and zero modulo two.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace GeneralizedMotzkinModPSymmetricConstantTermZeroDensityFormula

open MetaMathlibExt

private theorem initial_values (r : ℕ) (hr : r < 5) :
    centralTrinomial 1 1 r = ([1, 1, 3, 7, 19] : List ℤ)[r]! := by
  have hv := congrArg (fun l : List ℤ => l[r]!) centralTrinomial_one_one_values
  interval_cases r <;> simpa using hv

private theorem nonzero_five (n : ℕ) : ¬(centralTrinomial 1 1 n ≡ 0 [ZMOD 5]) := by
  apply centralTrinomial_mod_prime_ne_zero 1 1 5 n (by decide)
  intro r hr
  rw [initial_values r hr]
  interval_cases r <;> decide

private theorem nonzero_two (n : ℕ) : ¬(centralTrinomial 1 1 n ≡ 0 [ZMOD 2]) := by
  apply centralTrinomial_mod_prime_ne_zero 1 1 2 n (by decide)
  intro r hr
  rw [initial_values r (by omega)]
  interval_cases r <;> decide

@[expose] public section

theorem consecutive_difference :
    ({n | -centralTrinomial 1 1 n + centralTrinomial 1 1 (n + 1) ≡ 0 [ZMOD 5]} : Set ℕ).HasDensity
      (1 / 4) := by
  have ht := symmetricConstantTerm_zero_density_formula 1 1 (by decide)
    (fun i => if i = 0 then -1 else 1) 1 5 (by decide) (by decide) nonzero_five
  have h₀ : centralTrinomial 1 1 0 = 1 := initial_values 0 (by decide)
  have h₁ : centralTrinomial 1 1 1 = 1 := initial_values 1 (by decide)
  have h₂ : centralTrinomial 1 1 2 = 3 := initial_values 2 (by decide)
  have h₃ : centralTrinomial 1 1 3 = 7 := initial_values 3 (by decide)
  have h₄ : centralTrinomial 1 1 4 = 19 := initial_values 4 (by decide)
  norm_num [Finset.range_add_one, Finset.filter_insert, Finset.filter_singleton,
    Finset.product_eq_sprod, h₀, h₁, h₂, h₃, h₄, Int.ModEq] at ht
  simpa only [Int.ModEq, Int.zero_emod, add_comm] using ht

theorem carry_pair_sets :
    ((Finset.range 4).filter (fun m =>
      centralTrinomial 1 1 m * (-centralTrinomial 1 1 4) ≡
        -(centralTrinomial 1 1 (m + 1) * centralTrinomial 1 1 0) [ZMOD 5])) = {2} ∧
    ((Finset.range 4).filter (fun m =>
      centralTrinomial 1 1 m * (-centralTrinomial 1 1 4) ≡
        -(centralTrinomial 1 1 4 * centralTrinomial 1 1 (m + 1) *
          centralTrinomial 1 1 0) [ZMOD 5])) = {0} := by
  have h₀ : centralTrinomial 1 1 0 = 1 := initial_values 0 (by decide)
  have h₁ : centralTrinomial 1 1 1 = 1 := initial_values 1 (by decide)
  have h₂ : centralTrinomial 1 1 2 = 3 := initial_values 2 (by decide)
  have h₃ : centralTrinomial 1 1 3 = 7 := initial_values 3 (by decide)
  have h₄ : centralTrinomial 1 1 4 = 19 := initial_values 4 (by decide)
  norm_num [Finset.range_add_one, Finset.filter_insert, Finset.filter_singleton,
    h₀, h₁, h₂, h₃, h₄, Int.ModEq]

theorem binary_consecutive_difference :
    ({n | -centralTrinomial 1 1 n + centralTrinomial 1 1 (n + 1) ≡ 0 [ZMOD 2]} : Set ℕ).HasDensity
      1 := by
  have ht := symmetricConstantTerm_zero_density_formula 1 1 (by decide)
    (fun i => if i = 0 then -1 else 1) 1 2 (by decide) (by decide) nonzero_two
  have h₀ : centralTrinomial 1 1 0 = 1 := initial_values 0 (by decide)
  have h₁ : centralTrinomial 1 1 1 = 1 := initial_values 1 (by decide)
  norm_num [Finset.range_add_one, Finset.filter_insert, Finset.filter_singleton,
    Finset.product_eq_sprod, h₀, h₁, Int.ModEq] at ht
  simpa only [Int.ModEq, Int.zero_emod, add_comm] using ht

theorem binary_nonzero_sequence :
    ({n | centralTrinomial 1 1 n ≡ 0 [ZMOD 2]} : Set ℕ).HasDensity 0 := by
  have ht := symmetricConstantTerm_zero_density_formula 1 1 (by decide)
    (fun i => if i = 0 then 1 else 0) 1 2 (by decide) (by decide) nonzero_two
  have h₀ : centralTrinomial 1 1 0 = 1 := initial_values 0 (by decide)
  have h₁ : centralTrinomial 1 1 1 = 1 := initial_values 1 (by decide)
  norm_num [Finset.range_add_one, Finset.filter_insert, Finset.filter_singleton,
    Finset.product_eq_sprod, h₀, h₁, Int.ModEq] at ht
  simpa only [Int.ModEq, Int.zero_emod, add_comm] using ht

end

end GeneralizedMotzkinModPSymmetricConstantTermZeroDensityFormula
end MathlibExtTest.Combinatorics.Enumerative
