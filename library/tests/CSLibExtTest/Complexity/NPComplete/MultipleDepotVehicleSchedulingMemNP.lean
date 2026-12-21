/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingMemNP

/-!
# Tests for MULTIPLE-DEPOT VEHICLE SCHEDULING in NP

Use the verifier guaranteed by membership on a tight schedule, the empty schedule and a
truncated input.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipleDepotVehicleSchedulingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultipleDepotVehicleScheduling

-- Depot 0 covers trips 0 and 2 at cost 3 + 5 + 2. Depot 1 covers trip 1 at cost 4 + 2.
private abbrev splitTrips : MultipleDepotVehicleSchedulingInstance :=
  ([(0, 3), (1, 2), (5, 6)], [[0, 0, 2], [0, 0, 0], [0, 0, 0]],
    [[0, 0, 5], [0, 0, 0], [0, 0, 0]], [(1, [3, 0, 0], [0, 0, 2]), (1, [0, 4, 0], [0, 2, 0])], 16)

private theorem split_accepted :
    multipleDepotVehicleSchedulingDec (bitEncode splitTrips) = true := by
  simp only [multipleDepotVehicleSchedulingDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed depots numTrips; decide, [(0, [0, 2]), (1, [1])],
    by unfold depots FeasiblePair; decide, by unfold numTrips; decide,
    by unfold depots; decide, by unfold scheduleCost depots; decide⟩

-- Zero trips need no vehicles, even if neither depot can dispatch one.
private abbrev emptyDay : MultipleDepotVehicleSchedulingInstance :=
  ([], [], [], [(0, [], []), (0, [], [])], 0)

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∀ i ∈ [splitTrips, emptyDay], ∃ w : List Bool,
      w.length ≤ p.eval (bitEncode i).length ∧ v (bitEncode i, w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval 1 ∧ v ([true], w) = true := by
  obtain ⟨p, v, hp, h⟩ := multipleDepotVehicleScheduling_mem_NP
  refine ⟨p, v, hp, ?_, ?_⟩
  · intro i hi
    apply (h _).mp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact split_accepted
    · simp only [multipleDepotVehicleSchedulingDec, bitDecode_bitEncode, decide_eq_true_eq]
      exact ⟨by unfold WellFormed depots numTrips; decide, [], by simp, List.Perm.nil,
        by simp, by simp⟩
  · intro hw
    have bad := (h [true]).mpr hw
    have hd : bitDecode (α := MultipleDepotVehicleSchedulingInstance) [true] = none := rfl
    simp [multipleDepotVehicleSchedulingDec, hd] at bad

end CSLibExtTest.Complexity.NPComplete.MultipleDepotVehicleSchedulingMemNP
