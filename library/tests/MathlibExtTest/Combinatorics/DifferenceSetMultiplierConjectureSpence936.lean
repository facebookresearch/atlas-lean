/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DifferenceSetMultiplierConjectureSpence936

namespace MathlibExt.Combinatorics.DifferenceSetMultiplierConjecture

/-- The multiplier conjecture for abelian difference sets is proved false by the `(936, 375, 150)`
set of Spence936, and the refutation is available under its name. -/
example : ¬ MultiplierConjecture := multiplierConjecture_refuted_936

/-- The `(936, 375, 150)` set is a difference set in `(ℤ/3)² × ℤ/104`. -/
example : IsDifferenceSet Spence936.D 936 375 150 := Spence936.isDifferenceSet

/-- The prime `5` divides the order `375 - 150 = 225`, does not divide `936`, and is not a
multiplier of that set. -/
example : ¬ IsMultiplier 5 Spence936.D := Spence936.not_isMultiplier_five

#print axioms multiplierConjecture_refuted_936

end MathlibExt.Combinatorics.DifferenceSetMultiplierConjecture
