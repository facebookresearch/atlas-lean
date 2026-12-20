/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MetricFacilityLocationMemNP

/-! # Tests for the metric facility location certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.MetricFacilityLocation

example : metricFacilityLocationDec ∈ Cslib.Complexity.NP := metricFacilityLocation_mem_NP

private abbrev twoSites : MetricFacilityLocationInstance :=
  (2, [[0, 3], [3, 0]], [(1, 8), (0, 4)], [5, 2], 10)

-- Location zero serves both demands. Its fee is paid once, in the second candidate slot.
example : Valid twoSites ([0, 1], [0, 0], [0, 4], [0, 6]) := by
  unfold Valid Shape Geometry Unique
  decide

-- The service charge must include the demand multiplier, even for a bill below budget.
example : ¬ Valid twoSites ([0, 1], [0, 0], [0, 4], [0, 3]) := by
  unfold Valid Shape Geometry Unique
  decide

-- Duplicating index zero cannot hide the second service charge.
example : ¬ Valid twoSites ([0, 0], [0, 0], [0, 4], [0, 0]) := by
  unfold Valid Shape Geometry Unique
  decide

-- A duplicate candidate is invalid even when the repeated fee is zero.
example : ¬ Valid (2, [[0, 3], [3, 0]], [(0, 0), (0, 0)], [5, 2], 10)
    ([0, 1], [0, 0], [0, 0], [0, 6]) := by
  unfold Valid Shape Geometry Unique
  decide

example : Valid (0, [], [], [], 1) ([], [], [], []) := by
  unfold Valid Shape Geometry Unique
  decide

-- Check the raw verifier as well as the decoded predicate. A truncated witness is rejected.
open MetaMathlibExt.BitstringEncoding (bitEncode) in
example : rawVerifier (bitEncode twoSites)
    (bitEncode (([0, 1], [0, 0], [0, 4], [0, 6]) : List ℕ × List ℕ × List ℕ × List ℕ)) = true := by
  decide +kernel

open MetaMathlibExt.BitstringEncoding (bitEncode) in
example : rawVerifier (bitEncode twoSites) [true] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.MetricFacilityLocation
