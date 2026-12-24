/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RestrictedSmoothMaxEndGenFun

/-!
# Tests for the restricted smooth capacity series
-/

namespace MathlibExtTest.Combinatorics.Enumerative.RestrictedSmoothMaxEndGenFun

open MetaMathlibExt Polynomial LaurentPolynomial

-- No repeated `1` is possible, so the empty product gives just `x`.
example : PowerSeries.mk (fun n => toLaurent (restrictedSmoothMaxEndCapacityDist n 1)) =
    PowerSeries.X := by
  rw [restrictedSmoothMaxEndCapacityDist_genFun 1 le_rfl]
  simp

-- At height two the first nonconstant capacity polynomial comes from `1212` and `1222`.
example : PowerSeries.coeff 4 (PowerSeries.X ^ 2 *
    PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X * PowerSeries.mk fun m =>
      T ((2 * m : ℕ) : ℤ) * invert (toLaurent (restrictedSmoothPlateauAreaDist m 1))) 1) =
      T 1 + 1 := by
  have h := restrictedSmoothMaxEndCapacityDist_genFun 2 (by decide)
  rw [show (2 : ℕ) - 1 = 1 from rfl, Finset.Icc_self, Finset.prod_singleton] at h
  rw [← h, PowerSeries.coeff_mk]
  have hw : wordsBoundedBy (wordsEndingIn (restrictedSmoothWords 4) 2) 2 =
      {![1, 2, 1, 2], ![1, 2, 2, 2]} := by decide
  rw [restrictedSmoothMaxEndCapacityDist, hw, capacityDist, Finset.sum_insert (by decide),
    Finset.sum_singleton, show wordCapacity ![1, 2, 1, 2] = 1 by decide,
    show wordCapacity ![1, 2, 2, 2] = 0 by decide, pow_one, pow_zero, map_add, toLaurent_X, map_one]

end MathlibExtTest.Combinatorics.Enumerative.RestrictedSmoothMaxEndGenFun
