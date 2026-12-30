/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlinedRegularCubicOverlinedCountThreePrimeModTwelve

/-!
# Tests for the three-regular congruences modulo twelve

Prime thirteen has Legendre symbol `-1` at `-6`. The tests exercise a prime-square
step in the coefficient congruence and both ends of the nonzero residue progression.

Source: Pujashree Buragohain and Nipen Saikia, *Some New Congruences for l-Regular Cubic
Partitions with Odd Parts Overlined*, INTEGERS 24 (2024), Article A101, Theorem 6,
eqs. (26), (27) (`integers-2024-A101-thm-6`).
-/

open MetaMathlibExt PowerSeries

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.RegularCubicOverlinedRegularCubicOverlinedCountThreePrimeModTwelve

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem thirteen_nonsquare : legendreSym 13 (-6) = -1 := by
  apply (legendreSym.eq_neg_one_iff 13).mpr
  change ¬ ∃ x : ZMod 13, (-6 : ZMod 13) = x * x
  decide

example : regularCubicOverlinedCount 3 5971 ≡ -6 [ZMOD 12] := by
  have hc : coeff 4 (qEulerProduct 4 * qEulerProduct 6) = -1 := by
    rw [coeff_mul]
    have ha : Finset.antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by decide
    rw [ha]
    norm_num [qEulerProduct_eq_expand 4 (by decide), qEulerProduct_eq_expand 6 (by decide),
      coeff_expand, coeff_pentagonalSeries_one]
    rw [← qEulerProduct_one, constantCoeff_qEulerProduct (by decide)]
  have h := (regularCubicOverlinedCount_three_prime_mod_twelve 13
    (by decide) thirteen_nonsquare 1).1 4
  simpa [hc] using h

example : regularCubicOverlinedCount 3 2019 ≡ 0 [ZMOD 12] ∧
    regularCubicOverlinedCount 3 3163 ≡ 0 [ZMOD 12] := by
  have h := (regularCubicOverlinedCount_three_prime_mod_twelve 13
    (by decide) thirteen_nonsquare 0).2
  exact ⟨h 1 1 (by decide) (by decide), h 1 12 (by decide) (by decide)⟩

-- The scale 18 is coprime to 13 but does not divide 24. Its first term survives
-- scaling by 13², while the square 3² fails the residue condition.
open MetaMathlibExt.RegularCubicOverlined in
example : coeff (13 ^ 2 * 18) (squareSeries 18 (by decide)) = 1 ∧
    coeff (9 * 18) (squareSeries 18 (by decide)) = 0 := by
  rw [scaled_squareSeries 13 (by decide) 18 (by decide) (by decide)]
  norm_num [squareSeries_coeff]

end MathlibExtTest.Combinatorics.Enumerative.Partition.RegularCubicOverlinedRegularCubicOverlinedCountThreePrimeModTwelve
