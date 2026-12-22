/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlinedRegularCubicOverlinedCountFiveModSixteenEight

/-!
# Tests of the congruences modulo 16, 8 and 6 for regular cubic partitions

These applications check the progression modulo 16 at index 15, all nine
admissible odd residue classes modulo 20 at indices 23 through 39 and the
prime-power progressions for levels five and three at the prime five.

Source: Pujashree Buragohain and Nipen Saikia, *Some New Congruences for l-Regular
Cubic Partitions with Odd Parts Overlined*, INTEGERS 24 (2024), Article A101,
Corollary 3, eqs. (76), (77).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace RegularCubicOverlinedRegularCubicOverlinedCountFiveModSixteenEight

open MetaMathlibExt

example : (16 : ℤ) ∣ regularCubicOverlinedCount 5 15 :=
  (regularCubicOverlinedCount_five_mod_sixteen_eight 1).1

example (j : Fin 9) : (8 : ℤ) ∣ regularCubicOverlinedCount 5 (23 + 2 * j.val) := by
  have hj : j.val + 1 ∈ Finset.Icc 1 9 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  convert (regularCubicOverlinedCount_five_mod_sixteen_eight 1).2 (j.val + 1) hj using 1
  congr 1
  omega

end RegularCubicOverlinedRegularCubicOverlinedCountFiveModSixteenEight
end MathlibExtTest.Combinatorics.Enumerative.Partition

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.FivePrimeProgressions

open MetaMathlibExt PowerSeries

-- At the smallest admissible prime the signed index is -1.
local instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem five_nonsquare : legendreSym 5 (-3) = -1 := by
  apply (legendreSym.eq_neg_one_iff 5).mpr
  change ¬ ∃ x : ZMod 5, (-3 : ZMod 5) = x * x
  decide

example : regularCubicOverlinedCount 5 41 ≡ -2 [ZMOD 8] := by
  have h := (regularCubicOverlinedCount_five_prime_mod_eight 5 (by decide)
    five_nonsquare (-1) (by decide) 1).1 0
  norm_num [constantCoeff_qEulerProduct (by decide : 1 ≤ 2)] at h
  exact h

example : regularCubicOverlinedCount 5 21 ≡ 4 [ZMOD 8] := by
  have h := (regularCubicOverlinedCount_five_prime_mod_eight 5 (by decide)
    five_nonsquare (-1) (by decide) 0).2.2.1 0
  norm_num [constantCoeff_qEulerProduct (by decide : 1 ≤ 1),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 4),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 8)] at h
  exact h

example : regularCubicOverlinedCount 5 91 ≡ 0 [ZMOD 8] ∧
    regularCubicOverlinedCount 5 1341 ≡ 0 [ZMOD 8] := by
  have h := regularCubicOverlinedCount_five_prime_mod_eight 5 (by decide)
    five_nonsquare (-1) (by decide) 0
  exact ⟨h.2.1 0 1 (by decide) (by decide), h.2.2.2 0 4 (by decide) (by decide)⟩

-- With two pentagonal factors the signs cancel, even for s = -1.
example : regularCubicOverlinedCount 3 33 ≡ 2 [ZMOD 6] := by
  have h := (regularCubicOverlinedCount_three_prime_mod_six 5 (by decide) five_nonsquare 1).1 0
  norm_num [constantCoeff_qEulerProduct (by decide : 1 ≤ 1),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 3)] at h
  exact h

example : regularCubicOverlinedCount 3 233 ≡ -2 [ZMOD 6] := by
  have hc : coeff 1 (qEulerProduct 1 * qEulerProduct 3) = -1 := by
    rw [coeff_one_mul, constantCoeff_qEulerProduct (by decide),
      constantCoeff_qEulerProduct (by decide), qEulerProduct_one, coeff_pentagonalSeries_one,
      qEulerProduct_eq_expand 3 (by decide), coeff_expand_of_not_dvd _ _ _ (by decide)]
    norm_num
  have h := (regularCubicOverlinedCount_three_prime_mod_six 5 (by decide) five_nonsquare 1).1 1
  simpa [hc] using h

-- Both endpoints of the allowed range for t, before and after a prime-square step.
example : regularCubicOverlinedCount 3 73 ≡ 0 [ZMOD 6] ∧
    regularCubicOverlinedCount 3 4833 ≡ 0 [ZMOD 6] := by
  have h := regularCubicOverlinedCount_three_prime_mod_six 5 (by decide) five_nonsquare
  exact ⟨(h 0).2 0 1 (by decide) (by decide), (h 1).2 0 4 (by decide) (by decide)⟩

end MathlibExtTest.Combinatorics.Enumerative.Partition.FivePrimeProgressions
