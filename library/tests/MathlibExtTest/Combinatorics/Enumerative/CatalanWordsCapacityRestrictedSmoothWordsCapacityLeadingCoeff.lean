/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.Combinatorics.Enumerative.CatalanWordsCapacityRestrictedSmoothWordsCapacityLeadingCoeff

/-!
# Tests for the number of maximum-capacity restricted smooth words

These examples cover lengths one through seven and all eight residue classes with `m = 2`.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace CatalanWordsCapacityRestrictedSmoothWordsCapacityLeadingCoeff

open MetaMathlibExt Polynomial

example : (capacityDist (restrictedSmoothWords 1)).leadingCoeff = 1 := by
  simpa [Nat.zero_add] using restrictedSmoothWords_capacity_leadingCoeff 0 1 (by decide) (by decide)

example : (capacityDist (restrictedSmoothWords 2)).leadingCoeff = 1 := by
  simpa [Nat.zero_add] using restrictedSmoothWords_capacity_leadingCoeff 0 2 (by decide) (by decide)

example : (capacityDist (restrictedSmoothWords 3)).leadingCoeff = 3 := by
  simpa [Nat.zero_add] using restrictedSmoothWords_capacity_leadingCoeff 0 3 (by decide) (by decide)

example : (capacityDist (restrictedSmoothWords 4)).leadingCoeff = 1 := by
  simpa [Nat.zero_add] using restrictedSmoothWords_capacity_leadingCoeff 0 4 (by decide) (by decide)

example : (capacityDist (restrictedSmoothWords 5)).leadingCoeff = 5 := by
  simpa [Nat.zero_add] using restrictedSmoothWords_capacity_leadingCoeff 0 5 (by decide) (by decide)

example : (capacityDist (restrictedSmoothWords 6)).leadingCoeff = 2 := by
  simpa [Nat.zero_add] using restrictedSmoothWords_capacity_leadingCoeff 0 6 (by decide) (by decide)

example : (capacityDist (restrictedSmoothWords 7)).leadingCoeff = 1 := by
  simpa [Nat.zero_add] using restrictedSmoothWords_capacity_leadingCoeff 0 7 (by decide) (by decide)

example : (capacityDist (restrictedSmoothWords 16)).leadingCoeff = 3 := by
  simpa using restrictedSmoothWords_capacity_leadingCoeff 2 0 (by decide) (by decide)

example : (capacityDist (restrictedSmoothWords 17)).leadingCoeff = 1 := by
  simpa using restrictedSmoothWords_capacity_leadingCoeff 2 1 (by decide) (by decide)

example : (capacityDist (restrictedSmoothWords 18)).leadingCoeff = 1 := by
  simpa using restrictedSmoothWords_capacity_leadingCoeff 2 2 (by decide) (by decide)

example : (capacityDist (restrictedSmoothWords 19)).leadingCoeff = 3 := by
  simpa using restrictedSmoothWords_capacity_leadingCoeff 2 3 (by decide) (by decide)

example : (capacityDist (restrictedSmoothWords 20)).leadingCoeff = 1 := by
  simpa using restrictedSmoothWords_capacity_leadingCoeff 2 4 (by decide) (by decide)

example : (capacityDist (restrictedSmoothWords 21)).leadingCoeff = 5 := by
  simpa using restrictedSmoothWords_capacity_leadingCoeff 2 5 (by decide) (by decide)

example : (capacityDist (restrictedSmoothWords 22)).leadingCoeff = 4 := by
  simpa using restrictedSmoothWords_capacity_leadingCoeff 2 6 (by decide) (by decide)

example : (capacityDist (restrictedSmoothWords 23)).leadingCoeff = 1 := by
  simpa using restrictedSmoothWords_capacity_leadingCoeff 2 7 (by decide) (by decide)

end CatalanWordsCapacityRestrictedSmoothWordsCapacityLeadingCoeff
end MathlibExtTest.Combinatorics.Enumerative
