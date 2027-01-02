/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SphereRestrictionExponentUpperBoundFourHolds

/-!
# Tests for the upper bound four

The restriction exponent lies in the finite interval from three to four.
-/

open scoped ENNReal
open MathlibExt.Analysis.SphereRestrictionExponentWanted

example : (3 : ENNReal) ≤ restrictionExponent ∧ restrictionExponent ≤ (4 : ENNReal) := by
  exact ⟨lowerBoundThree_holds, upperBoundFour_holds⟩

example : restrictionExponent ≠ ⊤ := by
  exact ne_top_of_le_ne_top (by norm_num : (4 : ENNReal) ≠ ⊤) upperBoundFour_holds

example : restrictionExponent < (5 : ENNReal) := by
  exact lt_of_le_of_lt upperBoundFour_holds (by norm_num)
