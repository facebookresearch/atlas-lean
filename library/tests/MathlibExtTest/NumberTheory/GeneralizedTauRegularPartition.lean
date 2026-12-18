/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedTauRegularPartition

/-!
# Tests for Ramanujan's tau congruences modulo divisors of 24

Concrete divisibility examples exercise every residue in
`MetaMathlibExt.ramanujanTau_modEq_divisors_twentyfour` at a positive progression index.

## References

S. Sriram and A. David Christopher, *Congruences Relating Regular Partition
Functions, a Generalized Tau Function, and Partition Function Weighted Composition Sums*,
INTEGERS 24 (2024), Article A39 (arXiv:2509.26559).
-/

namespace MathlibExtTest.NumberTheory.GeneralizedTauRegularPartition

open MetaMathlibExt

example : (24 : ℤ) ∣ generalizedTau 24 26 :=
  Int.modEq_zero_iff_dvd.mp
    ((ramanujanTau_modEq_divisors_twentyfour 1).1 1 (by decide))

example : (24 : ℤ) ∣ generalizedTau 24 30 :=
  Int.modEq_zero_iff_dvd.mp
    ((ramanujanTau_modEq_divisors_twentyfour 1).1 5 (by decide))

example : (24 : ℤ) ∣ generalizedTau 24 32 :=
  Int.modEq_zero_iff_dvd.mp
    ((ramanujanTau_modEq_divisors_twentyfour 1).1 7 (by decide))

example : (24 : ℤ) ∣ generalizedTau 24 36 :=
  Int.modEq_zero_iff_dvd.mp
    ((ramanujanTau_modEq_divisors_twentyfour 1).1 11 (by decide))

example : (24 : ℤ) ∣ generalizedTau 24 38 :=
  Int.modEq_zero_iff_dvd.mp
    ((ramanujanTau_modEq_divisors_twentyfour 1).1 13 (by decide))

example : (24 : ℤ) ∣ generalizedTau 24 42 :=
  Int.modEq_zero_iff_dvd.mp
    ((ramanujanTau_modEq_divisors_twentyfour 1).1 17 (by decide))

example : (24 : ℤ) ∣ generalizedTau 24 44 :=
  Int.modEq_zero_iff_dvd.mp
    ((ramanujanTau_modEq_divisors_twentyfour 1).1 19 (by decide))

example : (24 : ℤ) ∣ generalizedTau 24 48 :=
  Int.modEq_zero_iff_dvd.mp
    ((ramanujanTau_modEq_divisors_twentyfour 1).1 23 (by decide))

example : (6 : ℤ) ∣ generalizedTau 24 29 :=
  Int.modEq_zero_iff_dvd.mp
    ((ramanujanTau_modEq_divisors_twentyfour 1).2.1 4 (by decide))

example : (6 : ℤ) ∣ generalizedTau 24 45 :=
  Int.modEq_zero_iff_dvd.mp
    ((ramanujanTau_modEq_divisors_twentyfour 1).2.1 20 (by decide))

example : (8 : ℤ) ∣ generalizedTau 24 28 :=
  Int.modEq_zero_iff_dvd.mp
    ((ramanujanTau_modEq_divisors_twentyfour 1).2.2.1 3 (by decide))

example : (8 : ℤ) ∣ generalizedTau 24 34 :=
  Int.modEq_zero_iff_dvd.mp
    ((ramanujanTau_modEq_divisors_twentyfour 1).2.2.1 9 (by decide))

example : (8 : ℤ) ∣ generalizedTau 24 31 :=
  Int.modEq_zero_iff_dvd.mp
    ((ramanujanTau_modEq_divisors_twentyfour 1).2.2.1 6 (by decide))

example : (8 : ℤ) ∣ generalizedTau 24 40 :=
  Int.modEq_zero_iff_dvd.mp
    ((ramanujanTau_modEq_divisors_twentyfour 1).2.2.1 15 (by decide))

example : (3 : ℤ) ∣ generalizedTau 24 33 :=
  Int.modEq_zero_iff_dvd.mp
    ((ramanujanTau_modEq_divisors_twentyfour 1).2.2.2.1 8 (by decide))

example : (3 : ℤ) ∣ generalizedTau 24 41 :=
  Int.modEq_zero_iff_dvd.mp
    ((ramanujanTau_modEq_divisors_twentyfour 1).2.2.2.1 16 (by decide))

example : (2 : ℤ) ∣ generalizedTau 24 37 :=
  Int.modEq_zero_iff_dvd.mp (ramanujanTau_modEq_divisors_twentyfour 1).2.2.2.2

end MathlibExtTest.NumberTheory.GeneralizedTauRegularPartition
