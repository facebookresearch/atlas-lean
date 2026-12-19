/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTreesMemNP

/-!
# Tests of the tree routing certificate

The single edge is listed towards the depot and traversed in both directions. The tests also
cover a stationary pickup, an empty fleet and a malformed input to the NP verifier.
-/

namespace CSLibExtTest.Complexity.NPComplete.CapacitatedVehicleRoutingTreesMemNP

open MetaMathlibExt.Complexity.NPComplete.CapacitatedVehicleRoutingTrees
open MetaMathlibExt.BitstringEncoding

private abbrev trip : CapacitatedVehicleRoutingTreesInstance :=
  (2, [(1, 0, 3)], [0, 2], 2, 1, 3, 19)

-- Both traversals cost 9. The outward journey ends with a pickup of weight 2.
private def receipt : Cert :=
  ([(1, 0)], [(1, 0)], [1], [0, 1], 19,
    [(19, 18, 0, 2, 18,
      [(1, 0, 9, 1, 9, [(2, 6), (1, 3)]), (0, 0, 0, 0, 9, [(2, 6), (1, 3)])])])

private theorem passes : Accept trip receipt := by
  refine ⟨⟨.cons ⟨rfl, rfl⟩ .nil, by decide, rfl, rfl, ?_, ?_⟩, ?_⟩
  · simp [receipt, Span]
  · simp [receipt, Joins]
  · simp [receipt, Fleet, Span, Link, depot, RouteOk, Step, Picks, Marked, Joins, MulStep, blank]

-- A forged charge of 8 cannot use the same multiplication trace.
example : ¬ Span (MulStep 3) (3, 8) [(2, 6), (1, 3)] (0, 0) := by
  simp [Span, MulStep]

-- A positive demand at the depot needs a vehicle but no movement.
example : Accept (1, [], [5], 5, 4, 0, 4)
    ([], [], [], [0], 4, [(4, 0, 0, 5, 0, [(0, 0, 0, 1, 0, [])])]) := by
  refine ⟨⟨.nil, by decide, rfl, rfl, by simp [Span], by simp⟩, ?_⟩
  simp [Fleet, Span, Link, depot, RouteOk, Step, Picks, Marked, blank]

-- With no demand even a zero budget and a positive vehicle fee allow the empty fleet.
example : Accept (1, [], [0], 0, 4, 1, 0) ([], [], [], [0], 0, []) := by
  refine ⟨⟨.nil, by decide, rfl, rfl, by simp [Span], by simp⟩, ?_⟩
  simp [Fleet, Span, Link, depot]

-- The same polynomial verifier has a short witness for the trip and none for the empty string.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode trip).length ∧ V (bitEncode trip, w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval 0 ∧ V ([], w) = true := by
  obtain ⟨p, V, ht, h⟩ := capacitatedVehicleRoutingTrees_mem_NP
  refine ⟨p, V, ht, (h _).mp ?_, fun hw => ?_⟩
  · simpa [capacitatedVehicleRoutingTreesDec, bitDecode_bitEncode] using sound passes
  · have : capacitatedVehicleRoutingTreesDec [] = true := (h []).mpr hw
    exact Bool.false_ne_true this

end CSLibExtTest.Complexity.NPComplete.CapacitatedVehicleRoutingTreesMemNP
