/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CatalanWordsCapacitySmoothWordsCapacityNatDegree

/-!
# Tests for the maximum capacity of smooth words

These instances cover all four residue classes with `m = 2`.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.CatalanWordsCapacitySmoothWordsCapacityNatDegree

open MetaMathlibExt

example : (capacityDist (smoothWords 8)).natDegree = 6 := by
  simpa using smoothWords_capacity_natDegree 2 0 (by decide) (by decide)

example : (capacityDist (smoothWords 9)).natDegree = 8 := by
  simpa using smoothWords_capacity_natDegree 2 1 (by decide) (by decide)

example : (capacityDist (smoothWords 10)).natDegree = 10 := by
  simpa using smoothWords_capacity_natDegree 2 2 (by decide) (by decide)

example : (capacityDist (smoothWords 11)).natDegree = 12 := by
  simpa using smoothWords_capacity_natDegree 2 3 (by decide) (by decide)

end MathlibExtTest.Combinatorics.Enumerative.CatalanWordsCapacitySmoothWordsCapacityNatDegree
