/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TravelingRepairmanHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import Mathlib.Tactic.IntervalCases

/-!
# SAT reduces to TRAVELING REPAIRMAN (MINIMUM LATENCY): tests

The map from graphs to instances on two graphs: the path `0 - 1` becomes the instance with an
apex at distance `1` from every vertex, distance `1` along the edge, and the bound `0 + 1 + 2`,
while two isolated vertices, with fewer edges than a Hamiltonian path needs, become the malformed
instance. Instances of the shape the map produces: the path `0 - 1` gives a yes-instance through
the route that leaves the apex and follows the path, and two isolated vertices with an apex, an
instance of the same shape built by hand, give a no-instance. NP-hardness follows from the
reduction.
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete TravelingRepairman
open Cslib.Complexity

-- The map sends the path `0 - 1` to its instance with the apex `2` and the bound `3`.
example : image (2, [(0, 1)]) = (3, [[0, 1, 1], [1, 0, 1], [1, 1, 0]], 2, 3) := by decide

-- Two isolated vertices have fewer edges than a Hamiltonian path needs: the map sends them to the
-- malformed instance.
example : image (2, []) = (0, [], 0, 0) := by decide

-- The path `0 - 1` with the apex `2`: the route `2, 0, 1` has latency `0 + 1 + 2 = 3`.
example : travelingRepairmanDec
    (bitEncode ((3, [[0, 1, 1], [1, 0, 1], [1, 1, 0]], 2, 3) : TravelingRepairmanInstance)) =
      true := by
  simp only [travelingRepairmanDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, [2, 0, 1], by decide, rfl, by decide⟩

-- Two isolated vertices with the apex `2`, built by hand (the map sends this graph to the
-- malformed instance, as above): the step between the two vertices costs `2`, so every route has
-- latency `0 + 1 + 3 = 4`.
example : travelingRepairmanDec
    (bitEncode ((3, [[0, 2, 1], [2, 0, 1], [1, 1, 0]], 2, 3) : TravelingRepairmanInstance)) =
      false := by
  simp only [travelingRepairmanDec, bitDecode_bitEncode, decide_eq_false_iff_not, not_and]
  rintro - ⟨route, hp, hh, hl⟩
  obtain ⟨σ, rfl⟩ := List.head?_eq_some_iff.mp hh
  have hlen := hp.length_eq
  have hnd := hp.nodup_iff.mpr List.nodup_range
  match σ, hlen, hnd, hp, hl with
  | [a, b], _, hnd, hp, hl =>
    have ha : a < 3 := List.mem_range.mp (hp.mem_iff.mp (by simp))
    have hb : b < 3 := List.mem_range.mp (hp.mem_iff.mp (by simp))
    interval_cases a <;> interval_cases b <;> first | exact absurd hl (by decide) | simp at hnd

-- SAT reduces to TRAVELING REPAIRMAN, so the problem is NP-hard.
example : NPHard travelingRepairmanDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_travelingRepairman
