/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZeckendorfVariationShift
import MathlibExt.NumberTheory.ZeckendorfVariationOne

open MetaMathlibExt

-- At the minimum order k = ℓ = 2 the common suffix is empty. The lift takes the
-- variation on 00 from one to zero, independently of the tail above 0010.
example {x : ℕ → Bool} (hx : x ∈ zeckAdic) (h5 : x 5 = false) (h4 : x 4 = false)
    (h3 : x 3 = true) (h2 : x 2 = false) : zeckAdicVariation 1 x = 0 := by
  refine zeckNIZ_variation_shift (ℓ := 2) (k := 2) (r := 1) (d := 1) le_rfl le_rfl
    (by decide) le_rfl (zeckAdicOfNat_mem_zeckAdic 0) ?_ ?_ x
    ⟨hx, h5, h4, h3, h2, fun i hi hi' => by omega⟩
  · rintro z ⟨hz, hz3, hz2, -⟩
    rw [mem_zeckNIZ_iff_interval le_rfl le_rfl hz, zeckAdicPrefixValue_succ 1,
      zeckAdicPrefixValue_succ 0, zeckAdicPrefixValue_zero, hz3, hz2]
    decide
  · rintro z ⟨hz, hz3, hz2, -⟩
    exact (zeckAdicVariation_one_of_mem_cylinder_even hz (d := 0) hz3 hz2
      (fun i hi hi' => by omega)).1

-- A nonempty suffix: 001 lifts to 00101. The input is F₄ + F₂ = 4, and 4 + 1 = F₅.
example : zeckAdicVariation 1 (zeckAdicOfNat 4) = -1 := by
  refine zeckNIZ_variation_shift (ℓ := 2) (k := 3) (r := 1) (d := 0) le_rfl le_rfl
    (by decide) (by decide) (zeckAdicOfNat_mem_zeckAdic 1) ?_ ?_ _
    ⟨zeckAdicOfNat_mem_zeckAdic 4, ?_, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨hz, hz4, hz3, h⟩
    have hz2 : z 2 = true := (h 2 le_rfl le_rfl).trans (by decide +kernel)
    rw [mem_zeckNIZ_iff_interval le_rfl (by decide) hz, zeckAdicPrefixValue_succ 2,
      zeckAdicPrefixValue_succ 1, zeckAdicPrefixValue_succ 0, zeckAdicPrefixValue_zero,
      hz4, hz3, hz2]
    decide
  · rintro z ⟨hz, hz4, hz3, h⟩
    have hz2 : z 2 = true := (h 2 le_rfl le_rfl).trans (by decide +kernel)
    exact (zeckAdicVariation_one_of_mem_cylinder_odd hz (d := 0) hz4 hz3 hz2
      (fun i hi hi' => by omega)).1
  all_goals decide +kernel
