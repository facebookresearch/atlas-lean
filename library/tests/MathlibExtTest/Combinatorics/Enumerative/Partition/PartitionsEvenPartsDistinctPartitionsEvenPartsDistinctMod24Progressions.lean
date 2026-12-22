/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.PartitionsEvenPartsDistinctPartitionsEvenPartsDistinctMod24Progressions
import Mathlib.Tactic.NormNum

/-!
# Tests for the congruences modulo 24 for partitions with distinct even parts

The first progression is checked at its starting point `43`, the second at `n = 1` (argument
`313`), the third through its divisibility by `8` at `358`, and the fourth through its
divisibility by `3` for every `n`. A final example states all four divisibilities at `n = 2`.

## References

Hemjyoti Nath, *New Congruences for Partitions Where the Even Parts Are Distinct*, INTEGERS 24
(2024), Article A79, Theorem 1.1.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace PartitionsEvenPartsDistinctPartitionsEvenPartsDistinctMod24Progressions

open MetaMathlibExt

example : distinctEvenPartsCount 43 ≡ 0 [MOD 24] := by
  simpa using (partitionsEvenPartsDistinct_mod24_progressions 0).1

example : 24 ∣ distinctEvenPartsCount 313 := by
  rw [← Nat.modEq_zero_iff_dvd]
  simpa using (partitionsEvenPartsDistinct_mod24_progressions 1).2.1

example : 8 ∣ distinctEvenPartsCount 358 := by
  have h : 24 ∣ distinctEvenPartsCount 358 := by
    rw [← Nat.modEq_zero_iff_dvd]
    simpa using (partitionsEvenPartsDistinct_mod24_progressions 1).2.2.1
  exact Nat.dvd_trans (by norm_num) h

example (n : ℕ) : 3 ∣ distinctEvenPartsCount (225 * n + 223) :=
  Nat.dvd_trans (by norm_num)
    (Nat.modEq_zero_iff_dvd.mp (partitionsEvenPartsDistinct_mod24_progressions n).2.2.2)

example : 24 ∣ distinctEvenPartsCount 493 ∧ 24 ∣ distinctEvenPartsCount 538 ∧
    24 ∣ distinctEvenPartsCount 583 ∧ 24 ∣ distinctEvenPartsCount 673 := by
  obtain ⟨h1, h2, h3, h4⟩ := partitionsEvenPartsDistinct_mod24_progressions 2
  exact ⟨Nat.modEq_zero_iff_dvd.mp h1, Nat.modEq_zero_iff_dvd.mp h2,
    Nat.modEq_zero_iff_dvd.mp h3, Nat.modEq_zero_iff_dvd.mp h4⟩

end PartitionsEvenPartsDistinctPartitionsEvenPartsDistinctMod24Progressions
end MathlibExtTest.Combinatorics.Enumerative.Partition
