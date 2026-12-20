/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DifferenceSetMultiplierConjecture

namespace MathlibExt.Combinatorics.DifferenceSetMultiplierConjecture

/-- The multiplier conjecture for abelian difference sets is proved false and available under its
name. -/
example : ¬ MultiplierConjecture := multiplierConjecture_refuted

/-- The `(765, 192, 48)` set of Kölsch is a difference set in `(ℤ/3)² × ℤ/85`. -/
example : IsDifferenceSet Koelsch.D 765 192 48 := Koelsch.isDifferenceSet

/-- The prime `2` divides the order `192 - 48 = 144`, does not divide `765`, and is not a
multiplier of that set. -/
example : ¬ IsMultiplier 2 Koelsch.D := Koelsch.not_isMultiplier_two

end MathlibExt.Combinatorics.DifferenceSetMultiplierConjecture
