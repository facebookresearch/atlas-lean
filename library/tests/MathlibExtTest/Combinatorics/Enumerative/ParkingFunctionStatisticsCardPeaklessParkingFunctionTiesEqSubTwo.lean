/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ParkingFunctionStatisticsCardPeaklessParkingFunctionTiesEqSubTwo

/-!
# Tests for peakless parking functions with `n - 2` ties

These tests check the count, both block orientations, the parking bound, and constant words.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.ParkingFunctionStatisticsCardPeaklessParkingFunctionTiesEqSubTwo

open MetaMathlibExt

private def counted (n : ℕ) : Finset (Fin n → Fin n) :=
  (Finset.univ.filter (fun f : Fin n → Fin n => IsParkingFunction n f)).filter
    (fun f => (∀ i j k, j.val = i.val + 1 → k.val = j.val + 1 →
      ¬ (f i < f j ∧ f k < f j)) ∧
      (Finset.univ.filter (fun i : Fin n => ∃ j : Fin n,
        j.val = i.val + 1 ∧ f i = f j)).card = n - 2)

example : (counted 3).card = 6 := by
  simpa [counted] using card_peakless_parkingFunction_ties_eq_sub_two 3 (by decide)

example : (counted 4).card = 12 := by
  simpa [counted] using card_peakless_parkingFunction_ties_eq_sub_two 4 (by decide)

example : counted 3 = {![0, 0, 1], ![0, 0, 2], ![0, 1, 1],
    ![1, 0, 0], ![2, 0, 0], ![1, 1, 0]} := by decide

example : ![0, 0, 2, 2] ∈ counted 4 ∧ ![2, 2, 0, 0] ∈ counted 4 := by decide

example : ![0, 0, 0, 1] ∈ counted 4 ∧ ![0, 0, 0, 3] ∈ counted 4 := by decide

example : ¬IsParkingFunction 4 ![0, 0, 3, 3] ∧
    (Finset.univ.filter (fun i : Fin 4 => ∃ j : Fin 4,
      j.val = i.val + 1 ∧ (![0, 0, 3, 3] : Fin 4 → Fin 4) i = ![0, 0, 3, 3] j)).card = 2 := by
  decide

example : ![0, 0, 0, 0] ∉ counted 4 := by decide

end MathlibExtTest.Combinatorics.Enumerative.ParkingFunctionStatisticsCardPeaklessParkingFunctionTiesEqSubTwo
