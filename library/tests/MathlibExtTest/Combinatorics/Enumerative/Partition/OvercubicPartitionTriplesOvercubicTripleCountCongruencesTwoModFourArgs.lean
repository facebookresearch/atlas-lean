/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesOvercubicTripleCountCongruencesTwoModFourArgs
import Mathlib.Tactic.Linarith

/-!
# Tests for overcubic partition triple congruences

The eight congruences for arguments congruent to two modulo four are applied at `n = 1` and
`α = 1`. The progression `576n + 24` is tested at zero and at a gap in Euler's series.

## References

* S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility Properties for
  Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Theorem 4, eqs. (9)-(15) and (17).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesOvercubicTripleCountCongruencesTwoModFourArgs

open MetaMathlibExt

example : (16 : ℤ) ∣ overcubicTripleCount 30 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa using (overcubicTripleCount_congruences_two_mod_four_args 1 1).1

example : (16 : ℤ) ∣ overcubicTripleCount 26 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa using (overcubicTripleCount_congruences_two_mod_four_args 1 1).2.1

example : (8 : ℤ) ∣ overcubicTripleCount 210 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa using (overcubicTripleCount_congruences_two_mod_four_args 1 1).2.2.1

example : (8 : ℤ) ∣ overcubicTripleCount 258 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa using (overcubicTripleCount_congruences_two_mod_four_args 1 1).2.2.2.1

example : (8 : ℤ) ∣ overcubicTripleCount 1890 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa using (overcubicTripleCount_congruences_two_mod_four_args 1 1).2.2.2.2.1

example : (8 : ℤ) ∣ overcubicTripleCount 2322 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa using (overcubicTripleCount_congruences_two_mod_four_args 1 1).2.2.2.2.2.1

example : (8 : ℤ) ∣ overcubicTripleCount 153090 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa using (overcubicTripleCount_congruences_two_mod_four_args 1 1).2.2.2.2.2.2.1

example : overcubicTripleCount 738 ≡ overcubicTripleCount 82 [ZMOD 8] := by
  simpa using (overcubicTripleCount_congruences_two_mod_four_args 1 1).2.2.2.2.2.2.2

open PowerSeries

example : overcubicTripleCount 24 ≡ 4 [ZMOD 8] := by
  simpa [coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct (le_refl 1)] using
    overcubicTripleCount_fiveHundredSeventySix_mul_add_twentyFour 0

example : (8 : ℤ) ∣ overcubicTripleCount 1752 := by
  have hgap : 3 ∉ Set.range pentagonal := by
    rintro ⟨k, hk⟩
    have h := two_mul_natCast_pentagonal k
    rw [hk] at h
    norm_num at h
    have hsmall : -2 < k ∧ k < 2 := by constructor <;> nlinarith
    rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl <;> norm_num at h
  have h := overcubicTripleCount_fiveHundredSeventySix_mul_add_twentyFour 3
  rw [qEulerProduct_one, coeff_pentagonalSeries_eq_zero _ hgap, mul_zero] at h
  exact Int.modEq_zero_iff_dvd.mp h

end MathlibExtTest.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesOvercubicTripleCountCongruencesTwoModFourArgs
