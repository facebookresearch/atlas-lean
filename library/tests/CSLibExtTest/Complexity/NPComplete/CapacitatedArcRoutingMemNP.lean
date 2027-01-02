/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CapacitatedArcRoutingMemNP

/-!
# Tests for the capacitated arc routing verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedArcRouting

open BitstringEncoding CarpProof

example : capacitatedArcRoutingDec ∈ Cslib.Complexity.NP := capacitatedArcRouting_mem_NP

#print axioms capacitatedArcRouting_mem_NP

-- Serve a demand of three once, traversing the road in both directions at cost two each.
private def bridgePlan : List Trip := [([1, 0], [(1, 0, 2, 3)])]

example (capacity budget : ℕ) :
    Accept (2, [(1, 0, 2, 3)], 0, capacity, budget) bridgePlan ↔ 3 ≤ capacity ∧ 4 ≤ budget := by
  simp [Accept, bridgePlan, WellFormed, endpoints, side, sides, price, -List.mem_map]

-- A stationary vehicle can account for zero demand without visiting the road.
example (demand : ℕ) :
    Accept (3, [(1, 2, 0, demand)], 0, demand, 0) [([], [(1, 2, 0, demand)])] ↔ demand = 0 := by
  simp [Accept, WellFormed, endpoints, side, sides]

-- The budget must cover both vehicles' whole trips, of costs two and four.
example (budget : ℕ) :
    Accept (3, [(0, 1, 1, 1), (0, 2, 2, 1)], 0, 1, budget)
      [([1, 0], [(0, 1, 1, 1)]), ([2, 0], [(0, 2, 2, 1)])] ↔ 6 ≤ budget := by
  simp [Accept, WellFormed, endpoints, side, sides, price, -List.mem_map]

-- A vehicle must return to the depot.
example (capacity budget : ℕ) :
    ¬Accept (2, [(1, 0, 2, 3)], 0, capacity, budget) [([1], [(1, 0, 2, 3)])] := by
  simp [Accept]

example : capacitatedArcRoutingDec [true] = false := by
  simp [capacitatedArcRoutingDec,
    show bitDecode (α := CapacitatedArcRoutingInstance) [true] = none by decide]

end MetaMathlibExt.Complexity.NPComplete.CapacitatedArcRouting
