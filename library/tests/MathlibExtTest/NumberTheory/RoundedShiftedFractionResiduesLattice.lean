/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RoundedShiftedFractionResiduesLattice

/-!
# Boundary checks for the shifted floor and lattice formulas
-/

namespace MetaMathlibExt

example : Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ 0} = 1 := by
  simpa [shiftedFloorResidueCount] using card_lattice_disc_eq_shiftedFloorResidueCount 0

example : shiftedFloorResidueCount 1 (1 / 2) 0 1 2 = 1 := by
  have h := (shiftedFloorResidueCount_eq_sum_floor_sub 1 2 (by decide) (1 / 2) 0
    (by norm_num) (by norm_num) le_rfl zero_lt_one (by norm_num)).1
  norm_num [Finset.sum_range_succ] at h
  exact_mod_cast h

-- For n = 4 the shifted quotients are 4, 2, 1, 1. Without the correction at residue one,
-- the floor sum would count five rather than two.
example : shiftedFloorResidueCount 4 (1 / 2) (1 / 2) 1 2 = 2 := by
  have h := (shiftedFloorResidueCount_eq_sum_floor_sub 4 2 (by decide) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num [Finset.sum_range_succ] at h
  exact_mod_cast h

-- The upper endpoint r = m represents the zero residue class.
example : shiftedFloorResidueCount 4 (1 / 2) (1 / 2) 2 2 = 2 := by
  have h := (shiftedFloorResidueCount_eq_sum_floor_sub 4 2 (by decide) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 2 (by decide)
      (by decide)
  norm_num [Finset.sum_range_succ] at h
  exact_mod_cast h

example (m : ℕ) (hm : 2 ≤ m) : (shiftedFloorResidueCount 0 0 0 1 m : ℤ) = 0 := by
  simpa using (shiftedFloorResidueCount_eq_sum_floor_sub 0 m hm 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

example : Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ 7} = 31 := by
  have h := card_eisenstein_ellipse_eq 7
  rw [(card_hexagonal_lattice_disc_eq 7).2] at h
  simpa only [Nat.cast_ofNat] using h.trans (by decide : _ = 31)

-- Split, inert and ramified primes give twelve, zero and six representations respectively.
example : (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = ((7 : ℕ) : ℤ)} : ℤ) = 12 := by
  rw [card_eisenstein_form_eq 7 (by decide)]
  decide +kernel

example : (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = ((2 : ℕ) : ℤ)} : ℤ) = 0 := by
  rw [card_eisenstein_form_eq 2 (by decide)]
  decide +kernel

example : (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = ((3 : ℕ) : ℤ)} : ℤ) = 6 := by
  rw [card_eisenstein_form_eq 3 (by decide)]
  decide +kernel

end MetaMathlibExt
