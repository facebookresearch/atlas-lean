/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FacilityLocationMemNP
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# FACILITY LOCATION NP membership tests

The tests extract the verifier that NP membership provides and run it on a yes-instance, on the
same instance with its budget written as a non-canonical binary payload, and on a no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.FacilityLocationMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FacilityLocation

-- Opening costs `1, 5`, assignment-cost rows `(1, 3)` and `(2, 3)`, budget `4`.
private abbrev yes : FacilityLocationInstance := ([1, 5], [[1, 3], [2, 3]], 4)

-- The same facilities and clients with budget `3`.
private abbrev no : FacilityLocationInstance := ([1, 5], [[1, 3], [2, 3]], 3)

-- Opening facility `0` and assigning both clients to it costs `1 + 1 + 2 = 4`.
private theorem yes_holds : WellFormed yes ∧ FacilityLocationFeasible yes := by
  refine ⟨by unfold WellFormed; decide, [0, 0], rfl, by decide, [0], by decide, ?_, by decide,
    by decide⟩
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  exact ⟨0, by decide, by simp [hf]⟩

private theorem yes_accepted : facilityLocationDec (bitEncode yes) = true := by
  simp [facilityLocationDec, bitDecode_bitEncode, yes_holds]

-- The facility of client `0` is open, so every plan costs at least its opening cost plus both
-- assignment costs, which is at least `4`.
private theorem no_rejected : facilityLocationDec (bitEncode no) = false := by
  have hf : ¬ FacilityLocationFeasible no := by
    rintro ⟨assign, -, hrange, used, -, -, hused, hcost⟩
    have h0 := hrange 0 (by decide)
    have h1 := hrange 1 (by decide)
    have hopen : [1, 5].getD (assign.getD 0 0) 0 ≤ (used.map fun f => [1, 5].getD f 0).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨_, hused 0 (by decide), rfl⟩)
    simp only [List.length_cons, List.length_nil, zero_add, Finset.sum_range_succ,
      Finset.sum_range_zero] at hcost
    have key : ∀ a < 2, ∀ b < 2,
        3 < [1, 5].getD a 0 + ([[1, 3], [2, 3]].getD 0 []).getD a 0 +
          ([[1, 3], [2, 3]].getD 1 []).getD b 0 := by decide
    have := key _ h0 _ h1
    omega
  simp [facilityLocationDec, bitDecode_bitEncode, hf]

-- The instance `yes` with its budget `4` written as the payload `(false, false)`: the binary
-- decoder of natural numbers supplies the missing leading `1`.
private def yesRaw : List Bool :=
  delimit (bitEncode ([1, 5] : List ℕ)) ++
    (delimit (bitEncode ([[1, 3], [2, 3]] : List (List ℕ))) ++ [false, false])

private theorem decode_yesRaw : bitDecode (α := FacilityLocationInstance) yesRaw = some yes := by
  decide

private theorem yesRaw_accepted : facilityLocationDec yesRaw = true := by
  simp [facilityLocationDec, decode_yesRaw, yes_holds]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode yes).length ∧ R (bitEncode yes, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval yesRaw.length ∧ R (yesRaw, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode no).length →
      R (bitEncode no, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := facilityLocation_mem_NP
  refine ⟨p, R, hR, (h _).mp yes_accepted, (h _).mp yesRaw_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode no, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [no_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.FacilityLocationMemNP
