/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.WeierstrassAdditionTheorem

import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassPValues

/-!
# Tests for the Weierstrass addition theorem

These examples exercise
`MathlibExt.Analysis.WeierstrassAdditionTheoremWanted.weierstrass_addition_theorem`
at rational period coordinates, at distinct half periods, and with one half period.
They also derive the subtraction formula using the parity of `℘` and `℘'`, and test
a repeated chord intersection at a quarter period.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.WeierstrassAdditionTheorem

open scoped PeriodPair
open MathlibExt.Analysis.WeierstrassAdditionTheoremWanted

example (L : PeriodPair) (z w : ℂ)
    (hw : w ∉ L.lattice) (hz : z ∉ L.lattice)
    (hadd : z + w ∉ L.lattice) (hsub : z - w ∉ L.lattice) :
    ℘[L] (z - w) = 1 / 4 * ((℘'[L] z + ℘'[L] w) / (℘[L] z - ℘[L] w)) ^ 2
      - ℘[L] z - ℘[L] w := by
  have hnw : -w ∉ L.lattice := fun h ↦ hw (by simpa using L.lattice.neg_mem h)
  simpa [sub_eq_add_neg] using weierstrass_addition_theorem L z (-w) hnw hz
    (by simpa only [sub_eq_add_neg] using hsub)
    (by simpa only [sub_neg_eq_add] using hadd)

example (L : PeriodPair) :
    ℘[L] (L.ω₁ / 3 + L.ω₂ / 3) =
      1 / 4 * ((℘'[L] (L.ω₁ / 3) - ℘'[L] (L.ω₂ / 3)) /
        (℘[L] (L.ω₁ / 3) - ℘[L] (L.ω₂ / 3))) ^ 2
        - ℘[L] (L.ω₁ / 3) - ℘[L] (L.ω₂ / 3) := by
  have hz : L.ω₁ / 3 ∉ L.lattice := by
    simpa [neg_div, neg_mul, inv_mul_eq_div, sub_eq_add_neg] using
      (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 3) (β := 0)).not.mpr
      (by norm_num)
  have hw : L.ω₂ / 3 ∉ L.lattice := by
    simpa [neg_div, neg_mul, inv_mul_eq_div, sub_eq_add_neg] using
      (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 0) (β := 1 / 3)).not.mpr
      (by norm_num)
  have hadd : L.ω₁ / 3 + L.ω₂ / 3 ∉ L.lattice := by
    simpa [neg_div, neg_mul, inv_mul_eq_div, sub_eq_add_neg] using
      (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 3) (β := 1 / 3)).not.mpr
      (by norm_num)
  have hsub : L.ω₁ / 3 - L.ω₂ / 3 ∉ L.lattice := by
    simpa [neg_div, neg_mul, inv_mul_eq_div, sub_eq_add_neg] using
      (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 3) (β := -1 / 3)).not.mpr
      (by norm_num)
  exact weierstrass_addition_theorem L (L.ω₁ / 3) (L.ω₂ / 3) hw hz hadd hsub

example (L : PeriodPair) :
    ℘[L] (L.ω₁ / 2 + L.ω₂ / 2) = -℘[L] (L.ω₁ / 2) - ℘[L] (L.ω₂ / 2) := by
  have hadd : L.ω₁ / 2 + L.ω₂ / 2 ∉ L.lattice := by
    simpa [neg_div, neg_mul, inv_mul_eq_div, sub_eq_add_neg] using
      (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).not.mpr
      (by norm_num)
  have hsub : L.ω₁ / 2 - L.ω₂ / 2 ∉ L.lattice := by
    simpa [neg_div, neg_mul, inv_mul_eq_div, sub_eq_add_neg] using
      (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := -1 / 2)).not.mpr
      (by norm_num)
  have hz' : ℘'[L] (L.ω₁ / 2) = 0 :=
    (L.derivWeierstrassP_eq_zero_iff L.ω₁_div_two_notMem_lattice).mpr
      (by rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₁_mem_lattice)
  have hw' : ℘'[L] (L.ω₂ / 2) = 0 :=
    (L.derivWeierstrassP_eq_zero_iff L.ω₂_div_two_notMem_lattice).mpr
      (by rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₂_mem_lattice)
  simpa only [hz', hw', sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_sub] using
    weierstrass_addition_theorem L (L.ω₁ / 2) (L.ω₂ / 2)
      L.ω₂_div_two_notMem_lattice L.ω₁_div_two_notMem_lattice hadd hsub

example (L : PeriodPair) :
    ℘[L] (L.ω₁ / 2 + L.ω₂ / 3) =
      1 / 4 * ((-℘'[L] (L.ω₂ / 3)) /
        (℘[L] (L.ω₁ / 2) - ℘[L] (L.ω₂ / 3))) ^ 2
        - ℘[L] (L.ω₁ / 2) - ℘[L] (L.ω₂ / 3) := by
  have hw : L.ω₂ / 3 ∉ L.lattice := by
    simpa [neg_div, neg_mul, inv_mul_eq_div, sub_eq_add_neg] using
      (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 0) (β := 1 / 3)).not.mpr
      (by norm_num)
  have hadd : L.ω₁ / 2 + L.ω₂ / 3 ∉ L.lattice := by
    simpa [neg_div, neg_mul, inv_mul_eq_div, sub_eq_add_neg] using
      (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 3)).not.mpr
      (by norm_num)
  have hsub : L.ω₁ / 2 - L.ω₂ / 3 ∉ L.lattice := by
    simpa [neg_div, neg_mul, inv_mul_eq_div, sub_eq_add_neg] using
      (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := -1 / 3)).not.mpr
      (by norm_num)
  have hz' : ℘'[L] (L.ω₁ / 2) = 0 :=
    (L.derivWeierstrassP_eq_zero_iff L.ω₁_div_two_notMem_lattice).mpr
      (by rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₁_mem_lattice)
  simpa only [hz', zero_sub] using
    weierstrass_addition_theorem L (L.ω₁ / 2) (L.ω₂ / 3) hw
      L.ω₁_div_two_notMem_lattice hadd hsub

example (L : PeriodPair) :
    1 / 4 * (℘'[L] (L.ω₁ / 4) /
      (℘[L] (L.ω₁ / 4) - ℘[L] (L.ω₁ / 2))) ^ 2 =
      2 * ℘[L] (L.ω₁ / 4) + ℘[L] (L.ω₁ / 2) := by
  have hz : L.ω₁ / 4 ∉ L.lattice := by
    simpa [inv_mul_eq_div] using
      (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 4) (β := 0)).not.mpr (by norm_num)
  have hw : -(L.ω₁ / 2) ∉ L.lattice := fun h ↦
    L.ω₁_div_two_notMem_lattice (by simpa using L.lattice.neg_mem h)
  have hadd : L.ω₁ / 4 + -(L.ω₁ / 2) ∉ L.lattice := by
    rw [show L.ω₁ / 4 + -(L.ω₁ / 2) = -(L.ω₁ / 4) by ring]
    exact fun h ↦ hz (by simpa using L.lattice.neg_mem h)
  have hsub : L.ω₁ / 4 - -(L.ω₁ / 2) ∉ L.lattice := by
    convert (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 3 / 4) (β := 0)).not.mpr
      (by norm_num) using 1
    norm_num
    ring_nf
  have hw' : ℘'[L] (L.ω₁ / 2) = 0 :=
    (L.derivWeierstrassP_eq_zero_iff L.ω₁_div_two_notMem_lattice).mpr
      (by rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₁_mem_lattice)
  have he := weierstrass_addition_theorem L (L.ω₁ / 4) (-(L.ω₁ / 2)) hw hz hadd hsub
  rw [show L.ω₁ / 4 + -(L.ω₁ / 2) = -(L.ω₁ / 4) by ring] at he
  simp only [L.weierstrassP_neg, L.derivWeierstrassP_neg, hw', neg_zero,
    sub_zero] at he
  linear_combination -he

end MathlibExtTest.Analysis.WeierstrassAdditionTheorem
