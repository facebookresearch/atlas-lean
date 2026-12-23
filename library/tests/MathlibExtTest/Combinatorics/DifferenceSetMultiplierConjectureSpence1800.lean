/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DifferenceSetMultiplierConjectureSpence1800

namespace MathlibExt.Combinatorics.DifferenceSetMultiplierConjecture

/-- The headline: a `(1800, 1029, 588)` difference set for which `7` is not a multiplier. -/
example : ∃ D : Finset Spence1800.G, IsDifferenceSet D 1800 1029 588 ∧ ¬ IsMultiplier 7 D :=
  Spence1800.exists_isDifferenceSet_1800_not_isMultiplier_seven

/-- The refutation of the multiplier conjecture, derived here from the headline. The prime `7`
divides `1029 - 588 = 441` and does not divide `1800`, so `MultiplierConjecture` would force `7`
to be a multiplier of `Spence1800.D`. -/
theorem multiplierConjecture_refuted_1800 : ¬ MultiplierConjecture := by
  intro h
  exact Spence1800.not_isMultiplier_seven
    (h Spence1800.G Spence1800.D 1800 1029 588 Spence1800.isDifferenceSet (by decide) (by decide) 7
      Nat.prime_seven (by decide) (by decide))

/-- The arithmetic side conditions used above: `7 ∣ 441` and `7 ∤ 1800`. -/
example : 7 ∣ 1029 - 588 ∧ ¬ 7 ∣ 1800 := by decide

#print axioms multiplierConjecture_refuted_1800

end MathlibExt.Combinatorics.DifferenceSetMultiplierConjecture
