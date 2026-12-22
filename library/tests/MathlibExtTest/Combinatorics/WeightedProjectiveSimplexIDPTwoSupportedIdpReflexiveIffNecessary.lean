/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedProjectiveSimplexIDPTwoSupportedIdpReflexiveIffNecessary

/-!
# Tests for IDP reflexive two-supported weighted simplices

The two classification families are exercised at positive multiplicities greater than one.
A nearby pair of weights fails the necessary condition.
-/

namespace MathlibExtTest.Combinatorics
namespace WeightedProjectiveSimplexIDPTwoSupportedIdpReflexiveIffNecessary

open MetaMathlibExt

theorem first_family :
    IsReflexive (weightedSimplexList [1, 1, 3, 3]) ∧
      HasIDP (weightedSimplexList [1, 1, 3, 3]) := by
  have h := (two_supported_idp_reflexive_iff_necessary ![1, 3] ![2, 2]
    (by decide) (by decide) (by decide)).mpr (by unfold SatisfiesSupportIDPNecessary; decide)
  exact h

theorem second_family :
    IsReflexive (weightedSimplexList [3, 3, 7, 7]) ∧
      HasIDP (weightedSimplexList [3, 3, 7, 7]) := by
  have h := (two_supported_idp_reflexive_iff_necessary ![3, 7] ![2, 2]
    (by decide) (by decide) (by decide)).mpr (by unfold SatisfiesSupportIDPNecessary; decide)
  exact h

theorem nearby_weights_fail :
    ¬(IsReflexive (weightedSimplexList [3, 3, 8, 8]) ∧
      HasIDP (weightedSimplexList [3, 3, 8, 8])) := by
  have hnecessary : ¬SatisfiesSupportIDPNecessary ![3, 8] ![2, 2] := by
    unfold SatisfiesSupportIDPNecessary
    decide
  intro h
  apply hnecessary
  apply (two_supported_idp_reflexive_iff_necessary ![3, 8] ![2, 2]
    (by decide) (by decide) (by decide)).mp
  exact h

end WeightedProjectiveSimplexIDPTwoSupportedIdpReflexiveIffNecessary
end MathlibExtTest.Combinatorics
