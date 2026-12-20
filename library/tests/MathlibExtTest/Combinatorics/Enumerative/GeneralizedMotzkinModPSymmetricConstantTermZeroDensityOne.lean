/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPSymmetricConstantTermZeroDensityOne
import Mathlib.Tactic.NormNum

/-!
# Tests for density-one zeros of shifted central trinomial combinations

Nontrivial combinations of consecutive central trinomial coefficients have density-one zeros
at an odd prime with nonzero discriminant, at an odd prime with zero discriminant, and in
characteristic two.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Lemma 2.
-/

namespace MathlibExtTest.Combinatorics.Enumerative

namespace GeneralizedMotzkinModPSymmetricConstantTermZeroDensityOne

open MetaMathlibExt

example : ({r | centralTrinomial 1 1 r + 2 * centralTrinomial 1 1 (r + 1) +
    3 * centralTrinomial 1 1 (r + 2) ≡ 0 [ZMOD 7]} : Set ℕ).HasDensity 1 := by
  have hT : centralTrinomial 1 1 3 = 7 := by
    have h := congrArg (fun L : List ℤ => L[3]?) centralTrinomial_one_one_values
    simpa using h
  have hzero : ∃ r : ℕ, centralTrinomial 1 1 r ≡ 0 [ZMOD 7] := by
    refine ⟨3, ?_⟩
    rw [hT]
    decide
  simpa [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one] using
    symmetricConstantTerm_zero_density_one 1 1 (by decide) (fun i => (i : ℤ) + 1)
      2 7 (by decide) (by decide) hzero

example : ({r | centralTrinomial 1 2 r - centralTrinomial 1 2 (r + 1) ≡
    0 [ZMOD 3]} : Set ℕ).HasDensity 1 := by
  have hT : centralTrinomial 1 2 2 = 6 := by
    have h := centralTrinomial_recurrence 1 2 0
    norm_num [centralTrinomial_zero, centralTrinomial_one] at h
    omega
  have hzero : ∃ r : ℕ, centralTrinomial 1 2 r ≡ 0 [ZMOD 3] := by
    refine ⟨2, ?_⟩
    rw [hT]
    decide
  simpa [Finset.sum_range_succ, sub_eq_add_neg] using
    symmetricConstantTerm_zero_density_one 1 2 (by decide) (fun i => (-1 : ℤ) ^ i)
      1 3 Nat.prime_three (by decide) hzero

example : ({r | centralTrinomial 1 0 r + centralTrinomial 1 0 (r + 1) ≡
    0 [ZMOD 2]} : Set ℕ).HasDensity 1 := by
  have hzero : ∃ r : ℕ, centralTrinomial 1 0 r ≡ 0 [ZMOD 2] := by
    refine ⟨1, ?_⟩
    rw [centralTrinomial_one]
  simpa [Finset.sum_range_succ] using
    symmetricConstantTerm_zero_density_one 1 0 (by decide) (fun _ => 1)
      1 2 Nat.prime_two (by decide) hzero

end GeneralizedMotzkinModPSymmetricConstantTermZeroDensityOne

end MathlibExtTest.Combinatorics.Enumerative
