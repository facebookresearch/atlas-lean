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

private theorem on_encodings (i : CapacitatedArcRoutingInstance) (c : Manifest) :
    verifyRoutes (bitEncode i, bitEncode c) = true ↔ Accept i c := by
  simp [verify_iff]

-- Serve a demand of three once, traversing the road in both directions at cost two each.
private def bridgePlan : Manifest := ([(1, 0)], 4, [(0, 4, 3, [(0, 3, 1, 0)], [(1, 2)])])

example (capacity budget : ℕ) :
    verifyRoutes (bitEncode ((2, [(1, 0, 2, 3)], 0, capacity, budget) :
      CapacitatedArcRoutingInstance), bitEncode bridgePlan) = true ↔
      3 ≤ capacity ∧ 4 ≤ budget := by
  rw [on_encodings]
  simp [Accept, bridgePlan, WellFormed, endpoints, ValidTrip, CarpProof.Balanced, Adjacent, Move,
    Crosses, Covers, label, List.forall₂_cons, and_comm, show (default : Trip).1 = 0 from rfl,
    show (default : Service).1 = 0 from rfl]

-- A stationary vehicle can account for zero demand without visiting the road.
example (demand : ℕ) :
    verifyRoutes (bitEncode ((3, [(1, 2, 0, demand)], 0, demand, 0) :
      CapacitatedArcRoutingInstance), bitEncode (([(1, 2)], 0,
        [(0, 0, demand, [(0, demand, 1, 2)], [])]) : Manifest)) = true ↔ demand = 0 := by
  rw [on_encodings]
  simp [Accept, WellFormed, endpoints, ValidTrip, CarpProof.Balanced, Adjacent, Move,
    Crosses, Covers, label, List.forall₂_cons, show (default : Trip).1 = 0 from rfl,
    show (default : Service).1 = 0 from rfl]

-- The balance after the first vehicle must cover the second vehicle's whole trip.
example (remaining : ℕ) :
    verifyRoutes (bitEncode ((3, [(0, 1, 1, 1), (0, 2, 2, 1)], 0, 1, 6) :
      CapacitatedArcRoutingInstance), bitEncode (([(0, 1), (0, 2)], 6,
        [(remaining, 2, 1, [(0, 1, 0, 1)], [(1, 1)]),
          (0, 4, 1, [(0, 1, 0, 2)], [(2, 2)])]) : Manifest)) = true ↔ remaining = 4 := by
  rw [on_encodings]
  simp [Accept, WellFormed, endpoints, ValidTrip, CarpProof.Balanced, Adjacent, Move,
    Crosses, Covers, label, List.forall₂_cons, show (default : Trip).1 = 0 from rfl,
    show (default : Service).1 = 0 from rfl]
  omega

example : verifyRoutes ([true], bitEncode bridgePlan) ≠ true := by
  simp [verify_iff, show bitDecode (α := CapacitatedArcRoutingInstance) [true] = none by decide]

end MetaMathlibExt.Complexity.NPComplete.CapacitatedArcRouting
