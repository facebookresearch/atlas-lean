/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ReducedUnicellularHypermonopolesCardReducedUnicellularHypermonopolesFinRotate

open MetaMathlibExt

-- With one hyperedge cycle the alternating sum has a single term: `r(n, 1) = H(n, 1)`.
example {n : ℕ} (hn : 2 ≤ n) :
    (Fintype.card {α : Equiv.Perm (Fin n) //
      cycleQuotientCount (α⁻¹ * finRotate n) = 1 ∧ (∀ i, α i ≠ i) ∧
        cycleQuotientCount α = 1} : ℤ) = cyclicProductNumber n 1 := by
  rw [card_reduced_unicellular_hypermonopoles_finRotate hn le_rfl (by omega)]
  simp

-- The value `r(7, 1) = H(7, 1) = 180`.
example : (Fintype.card {α : Equiv.Perm (Fin 7) //
    cycleQuotientCount (α⁻¹ * finRotate 7) = 1 ∧ (∀ i, α i ≠ i) ∧
      cycleQuotientCount α = 1} : ℤ) = 180 := by
  rw [card_reduced_unicellular_hypermonopoles_finRotate (by norm_num) le_rfl (by norm_num)]
  simp [cyclicProductNumber_small_values.2.2.2]

-- Two terms: `r(4, 2) = H(4, 2) - 4 H(3, 1) = 5 - 4 = 1`.
example : (Fintype.card {α : Equiv.Perm (Fin 4) //
    cycleQuotientCount (α⁻¹ * finRotate 4) = 1 ∧ (∀ i, α i ≠ i) ∧
      cycleQuotientCount α = 2} : ℤ) = 1 := by
  rw [card_reduced_unicellular_hypermonopoles_finRotate (by norm_num) (by norm_num)
    (by norm_num)]
  obtain ⟨h31, h42, -, -⟩ := cyclicProductNumber_small_values
  simp [Finset.sum_range_succ, h31, h42]

-- Two terms: `r(6, 2) = H(6, 2) - 6 H(5, 1) = 84 - 48 = 36`.
example : (Fintype.card {α : Equiv.Perm (Fin 6) //
    cycleQuotientCount (α⁻¹ * finRotate 6) = 1 ∧ (∀ i, α i ≠ i) ∧
      cycleQuotientCount α = 2} : ℤ) = 36 := by
  rw [card_reduced_unicellular_hypermonopoles_finRotate (by norm_num) (by norm_num)
    (by norm_num)]
  have h62 : cyclicProductNumber 6 2 = 84 := by decide
  have h51 : cyclicProductNumber 5 1 = 8 := cyclicProductNumber_small_values.2.2.1
  simp [Finset.sum_range_succ, h62, h51]
