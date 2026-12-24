/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.ThreeTermHofstadterFiveCycle

/-! # Tests for the five-cycle of the padded three-term Hofstadter-like recurrence -/

open MetaMathlibExt

-- K = 3 and μ = 6, so no arbitrary terms. The five-cycle runs through index 13, where
-- 2k + min(r + 2, 4) = μ for k = 2 and r = 0; at index 14 the term is 16, not K + 3k + μ = 15,
-- because the recurrence reads B(1) = 1 instead of a padded zero.
example : (List.range' 1 14).map (threeTermHofstadterTerm true [1, 2, 3, 9, 3, 6, 10, 5]) =
    ([1, 2, 3, 9, 3, 6, 10, 5, 12, 3, 11, 13, 5, 16] : List ℤ).map some := by
  decide

-- For odd μ = 7 the five-cycle runs through index K + 11 = 14 (k = 2, r = 1); at index 15 the
-- term is 4, not 3.
example : threeTermHofstadterTerm true [1, 2, 3, 10, 3, 6, 11, 5] 14 = some 16 ∧
    threeTermHofstadterTerm true [1, 2, 3, 10, 3, 6, 11, 5] 15 = some 4 := by
  decide

-- The general form applies beyond the endpoint K + ⌊(5μ - 15)/2⌋ = 11 of the source's range,
-- whatever the arbitrary term x.
example (x : ℤ) :
    threeTermHofstadterTerm true [1, 2, 3, x, 10, 3, 7, 11, 5] 14 = some 5 :=
  threeTermHofstadter_fiveCycle_of_le (K := 4) (mu := 6) (by decide) [x] rfl 2 0 (by decide)
    (by decide) (by decide)

-- The source's form at the last index of its range, K + ⌊(5μ - 15)/2⌋ = 5 + 15 = 20 for
-- K = 5 and μ = 9, whatever the arbitrary terms x and y.
example (x y : ℤ) :
    threeTermHofstadterTerm true [1, 2, 3, x, y, 14, 3, 8, 15, 5] 20 = some 5 :=
  threeTermHofstadter_fiveCycle (K := 5) (mu := 9) (by decide) (by decide) [x, y] rfl 3 0
    (by decide) (by decide) (by decide)
