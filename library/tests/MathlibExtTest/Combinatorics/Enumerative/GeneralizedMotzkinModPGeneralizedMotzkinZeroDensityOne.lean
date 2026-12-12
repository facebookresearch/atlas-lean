/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPGeneralizedMotzkinZeroDensityOne
import Mathlib.Tactic.NormNum

/-!
# Tests for density-one zeros of generalized Motzkin numbers

The density theorem is applied at an odd prime with nonzero discriminant, at an odd prime
with zero discriminant, and in characteristic two.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Theorem 3.
-/

namespace MathlibExtTest.Combinatorics.Enumerative

namespace GeneralizedMotzkinModPGeneralizedMotzkinZeroDensityOne

open MetaMathlibExt

example : ({n | generalizedMotzkin 1 1 n ≡ 0 [ZMOD 7]} : Set ℕ).HasDensity 1 := by
  have hT : centralTrinomial 1 1 3 = 7 := by
    have h := congrArg (fun L : List ℤ => L[3]?) centralTrinomial_one_one_values
    simpa using h
  apply generalizedMotzkin_zero_density_one 1 1 7 (by decide)
  refine ⟨3, by norm_num, ?_⟩
  rw [hT]
  decide

example : ({n | generalizedMotzkin 1 2 n ≡ 0 [ZMOD 3]} : Set ℕ).HasDensity 1 := by
  have hT0 : centralTrinomial 1 2 0 = 1 := by
    simp [centralTrinomial]
  have hT1 : centralTrinomial 1 2 1 = 2 := by
    simp only [centralTrinomial, pow_one, trinomialLaurent,
      ← LaurentPolynomial.single_eq_C,
      AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply]
    norm_num [Finsupp.single_apply]
  have hT2 : centralTrinomial 1 2 2 = 6 := by
    have h := centralTrinomial_recurrence 1 2 0
    norm_num [hT0, hT1] at h
    omega
  apply generalizedMotzkin_zero_density_one 1 2 3 Nat.prime_three
  refine ⟨2, by norm_num, ?_⟩
  rw [hT2]
  decide

example : ({n | generalizedMotzkin 1 0 n ≡ 0 [ZMOD 2]} : Set ℕ).HasDensity 1 := by
  apply generalizedMotzkin_zero_density_one 1 0 2 Nat.prime_two
  refine ⟨1, by norm_num, ?_⟩
  simp only [centralTrinomial, pow_one, trinomialLaurent,
    ← LaurentPolynomial.single_eq_C,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply]
  norm_num [Finsupp.single_apply, Int.ModEq]

end GeneralizedMotzkinModPGeneralizedMotzkinZeroDensityOne

end MathlibExtTest.Combinatorics.Enumerative
