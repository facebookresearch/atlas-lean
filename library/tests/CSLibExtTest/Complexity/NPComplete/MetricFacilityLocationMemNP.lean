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

-- Two locations at distance three, with demands five and two, building costs four and eight, and
-- the bound `K`.
private abbrev twoSites (K : ℕ) : MetricFacilityLocationInstance :=
  (2, [[0, 3], [3, 0]], [(1, 8), (0, 4)], [5, 2], K)

-- Location zero serves both demands. Its fee is paid once, in the second candidate slot, and the
-- unused candidate is free.
example : check (twoSites 10, [0, 0]) = true := by decide

-- The service charge must include the demand multiplier: without it the total would be seven.
example : check (twoSites 9, [0, 0]) = false := by decide

-- With a facility at each location, both fees are paid and the service is free.
example : check (twoSites 12, [0, 1]) = true ∧ check (twoSites 11, [0, 1]) = false := by decide

-- Every location needs its own entry, even though a missing entry reads as location zero.
example : check (twoSites 10, [0]) = false := by decide

-- The assignment may only use candidate locations.
example : check ((2, [[0, 3], [3, 0]], [(1, 8)], [5, 2], 30), [0, 0]) = false := by decide

-- A duplicate candidate is invalid even when the repeated fee is zero.
example : check ((2, [[0, 3], [3, 0]], [(0, 0), (0, 0)], [5, 2], 10), [0, 0]) = false := by decide

example : check ((0, [], [], [], 1), []) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.MetricFacilityLocation
