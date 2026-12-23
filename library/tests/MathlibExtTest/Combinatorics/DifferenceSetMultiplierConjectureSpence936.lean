/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DifferenceSetMultiplierConjectureSpence936

namespace MathlibExt.Combinatorics.DifferenceSetMultiplierConjecture

/-- The headline: a `(936, 375, 150)` difference set for which `5` is not a multiplier. -/
example : ∃ D : Finset Spence936.G, IsDifferenceSet D 936 375 150 ∧ ¬ IsMultiplier 5 D :=
  Spence936.exists_isDifferenceSet_936_not_isMultiplier_five

/-- The refutation of the multiplier conjecture, derived here from the headline. The prime `5`
divides `375 - 150 = 225` and does not divide `936`, so `MultiplierConjecture` would force `5` to be
a multiplier of `Spence936.D`. -/
theorem multiplierConjecture_refuted_936 : ¬ MultiplierConjecture := by
  intro h
  exact Spence936.not_isMultiplier_five
    (h Spence936.G Spence936.D 936 375 150 Spence936.isDifferenceSet (by decide) (by decide) 5
      Nat.prime_five (by decide) (by decide))

/-- The arithmetic side conditions used above: `5 ∣ 225` and `5 ∤ 936`. -/
example : 5 ∣ 375 - 150 ∧ ¬ 5 ∣ 936 := by decide

#print axioms multiplierConjecture_refuted_936

end MathlibExt.Combinatorics.DifferenceSetMultiplierConjecture
