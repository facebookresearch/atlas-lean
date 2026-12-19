/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlinedRegularCubicOverlinedCountNinePrimeModFour

/-!
# Tests for the nine-regular prime congruences

At the least admissible prime, check the first coefficient, a nonconstant coefficient
after one prime-square step, and both ends of the vanishing progression. The finite
nonsquare check follows the test in
`RegularCubicOverlinedRegularCubicOverlinedCountThreePrimeModTwelve`.
-/

open MetaMathlibExt PowerSeries

namespace MathlibExtTest.RegularCubicOverlinedNine

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma nonsquare : legendreSym 5 (-2) = -1 := by
  apply (legendreSym.eq_neg_one_iff 5).mpr
  change ¬ ∃ x : ZMod 5, (-2 : ZMod 5) = x * x
  decide

example : regularCubicOverlinedCount 9 5 ≡ 2 [ZMOD 4] := by
  have h := (regularCubicOverlinedCount_nine_prime_mod_four 5 (by decide) nonsquare 0).1 0
  simpa (disch := decide) [coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct] using h

example : regularCubicOverlinedCount 9 357 ≡ -2 [ZMOD 4] := by
  have h := (regularCubicOverlinedCount_nine_prime_mod_four 5 (by decide) nonsquare 1).1 1
  have hc : coeff 1 (qEulerProduct 1 * qEulerProduct 18) = -1 := by
    rw [coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]
    simp (disch := decide) [coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct,
      show coeff 1 (qEulerProduct 1) = -1 by rw [qEulerProduct_one, coeff_pentagonalSeries_one],
      show coeff 1 (qEulerProduct 18) = 0 by
        rw [qEulerProduct_eq_expand 18 (by decide), coeff_expand_of_not_dvd _ _ _ (by decide)]]
  simpa [hc] using h

example : regularCubicOverlinedCount 9 197 ≡ 0 [ZMOD 4] :=
  (regularCubicOverlinedCount_nine_prime_mod_four 5 (by decide) nonsquare 0).2 0 1
    (by decide) (by decide)

example : regularCubicOverlinedCount 9 7957 ≡ 0 [ZMOD 4] :=
  (regularCubicOverlinedCount_nine_prime_mod_four 5 (by decide) nonsquare 1).2 0 4
    (by decide) (by decide)

end MathlibExtTest.RegularCubicOverlinedNine
