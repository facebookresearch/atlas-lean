/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ParkingFunctionStatisticsCardPeaklessTielessFirstLtLast
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for peakless-tieless parking functions with first entry below the last

The theorem gives the counts `0, 1, 2, 6` at lengths one to four. Concrete words check
membership, the role of the endpoint condition, and that ties, peaks and non-parking
words are excluded.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6 (arXiv:2312.16786).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.ParkingFunctionStatisticsCardPeaklessTielessFirstLtLast

open MetaMathlibExt

set_option quotPrecheck false in
local notation "NoTies" w:max => ∀ i j, j.val = i.val + 1 → w i ≠ w j

set_option quotPrecheck false in
local notation "NoPeaks" w:max =>
  ∀ i j k, j.val = i.val + 1 → k.val = j.val + 1 → ¬ (w i < w j ∧ w k < w j)

set_option quotPrecheck false in
local notation "ptpfSet" n:max =>
  Finset.filter (fun f : Fin n → Fin n => IsParkingFunction n f ∧ (NoTies f) ∧ NoPeaks f)
    Finset.univ

set_option quotPrecheck false in
local notation "ptpfLt" m:max =>
  (ptpfSet m).filter (fun f => ∃ i j : Fin m, i.val = 0 ∧ j.val + 1 = m ∧ f i < f j)

/-- Length one: no word has its first entry below its last. -/
example : (ptpfLt 1).card = 0 := by
  have hfine : fineNumber 1 = 0 := by
    norm_num [fineNumber, Finset.sum_range_succ, Nat.choose]
  have h := (card_peakless_tieless_first_lt_last 0).trans hfine
  exact_mod_cast h

/-- Length two: only `(1, 2)`. -/
example : (ptpfLt 2).card = 1 := by
  have hfine : fineNumber 2 = 1 := by
    norm_num [fineNumber, Finset.sum_range_succ, Nat.choose]
  have h := (card_peakless_tieless_first_lt_last 1).trans hfine
  exact_mod_cast h

example : (ptpfLt 3).card = 2 := by
  have hfine : fineNumber 3 = 2 := by
    norm_num [fineNumber, Finset.sum_range_succ, Nat.choose]
  have h := (card_peakless_tieless_first_lt_last 2).trans hfine
  exact_mod_cast h

example : (ptpfLt 4).card = 6 := by
  have hfine : fineNumber 4 = 6 := by
    norm_num [fineNumber, Finset.sum_range_succ, Nat.choose]
  have h := (card_peakless_tieless_first_lt_last 3).trans hfine
  exact_mod_cast h

/-- The two words of length three are `(1, 2, 3)` and `(2, 1, 3)`. -/
example : (![0, 1, 2] : Fin 3 → Fin 3) ∈ ptpfLt 3 ∧ (![1, 0, 2] : Fin 3 → Fin 3) ∈ ptpfLt 3 := by
  decide

/-- `(3, 1, 2)` is peakless-tieless but its first entry exceeds its last. -/
example : (![2, 0, 1] : Fin 3 → Fin 3) ∈ ptpfSet 3 ∧ (![2, 0, 1] : Fin 3 → Fin 3) ∉ ptpfLt 3 := by
  decide

/-- `(1, 3, 2)` has a peak, `(1, 1, 2)` has a tie, and `(3, 2, 3)` is not a parking function. -/
example : ¬ (NoPeaks (![0, 2, 1] : Fin 3 → Fin 3)) ∧ ¬ (NoTies (![0, 0, 1] : Fin 3 → Fin 3)) ∧
    ¬ IsParkingFunction 3 (![2, 1, 2] : Fin 3 → Fin 3) := by
  decide

end MathlibExtTest.Combinatorics.Enumerative.ParkingFunctionStatisticsCardPeaklessTielessFirstLtLast
