/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.OesterleProductTable

/-!
# Tests for Oesterlé's table of lower bounds for his product
-/

set_option autoImplicit false

@[expose] public section

namespace OesterleProductTableTest

open MetaMathlibExt OesterleTwoAdic

/-- The table at `k = 4` is `1/96`, the product `1/3 · 1/4 · 1/3 · 3/8`. -/
example : tableBound 4 = 1 / 96 := by norm_num [tableBound]

/-- Over the primes `3` and `5` the product is at least `1/12`. -/
example : (1 / 12 : ℝ) ≤
    ∏ p ∈ ({3, 5} : Finset ℕ), (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1)) := by
  have hP : ∀ p ∈ ({3, 5} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    exacts [Nat.prime_three, Nat.prime_five]
  have h := tableBound_le_prod_factor ({3, 5} : Finset ℕ) hP (k := 2) (by decide)
  rwa [show tableBound 2 = 1 / 12 by norm_num [tableBound]] at h

#check @tableBound
#check @tableBound_pos
#check @sixth_mul_half_pow_card_le_prod_floor_sqrt
#check @three_quarters_mul_third_pow_card_le_prod_floor_sqrt
#check @tableBound_le_prod_factor

end OesterleProductTableTest
