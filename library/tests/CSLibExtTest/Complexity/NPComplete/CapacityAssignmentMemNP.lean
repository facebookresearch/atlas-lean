/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CapacityAssignmentMemNP

/-!
# CAPACITY ASSIGNMENT NP membership tests

The tests decide four instances and extract the verifier that NP membership provides: it accepts
a short certificate for an instance with an assignment within both bounds and for an encoding that
writes the capacity `2` without its most significant bit, and it rejects every short certificate
for a well-formed instance without such an assignment and for an encoding whose capacity list
writes `2` twice, once in each form, which a comparison of raw payloads would take for two
different capacities.
-/

namespace CSLibExtTest.Complexity.NPComplete.CapacityAssignmentMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CapacityAssignment

-- The rows of two links over the capacities `1` and `2`: link 0 has cost and delay penalty
-- `(1, 3)` at capacity `1` and `(2, 1)` at capacity `2`, link 1 has `(1, 2)` and `(3, 1)`. Link 0
-- is the link of the private `link` instances of
-- `CSLibExtTest/Complexity/NPComplete/CapacityAssignmentDefs.lean`, and the decisions below are
-- proved as there and as in `CSLibExtTest/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
private def rows : List (List (ℕ × ℕ)) := [[(1, 3), (2, 1)], [(1, 2), (3, 1)]]

-- With `K = J = 3`, capacity `2` for link 0 and capacity `1` for link 1 give total cost `3` and
-- total delay penalty `3`.
private def budget3 : CapacityAssignmentInstance := ([1, 2], rows, 3, 3)

private theorem budget3_accepted : capacityAssignmentDec (bitEncode budget3) = true := by
  classical
  simp only [capacityAssignmentDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed entry; decide,
    fun c => if c.1 = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩, by decide, by decide⟩

-- With `K = 2`, every assignment has total cost at least `2`, and the only one with total cost
-- `2`, capacity `1` for both links, has total delay penalty `5 > 3`.
private def budget2 : CapacityAssignmentInstance := ([1, 2], rows, 2, 3)

example : WellFormed budget2 := by
  unfold WellFormed entry
  decide

-- Adapted from the private `link12_infeasible` of
-- `CSLibExtTest/Complexity/NPComplete/CapacityAssignmentDefs.lean`.
private theorem budget2_infeasible : ¬ CapacityAssignmentFeasible budget2 := by
  rintro ⟨σ, hc, hd⟩
  change (∑ c : Fin 2, (entry budget2 c (σ c : Fin 2)).1) ≤ 2 at hc
  change (∑ c : Fin 2, (entry budget2 c (σ c : Fin 2)).2) ≤ 3 at hd
  rw [Fin.sum_univ_two] at hc hd
  have key : ∀ a b : Fin 2,
      ¬ ((entry budget2 ((0 : Fin 2) : ℕ) a).1 + (entry budget2 ((1 : Fin 2) : ℕ) b).1 ≤ 2 ∧
        (entry budget2 ((0 : Fin 2) : ℕ) a).2 + (entry budget2 ((1 : Fin 2) : ℕ) b).2 ≤ 3) := by
    decide
  exact key _ _ ⟨hc, hd⟩

private theorem budget2_rejected : capacityAssignmentDec (bitEncode budget2) = false := by
  classical
  simp only [capacityAssignmentDec, bitDecode_bitEncode, decide_eq_false_iff_not, not_and]
  exact fun _ => budget2_infeasible

-- The instance `budget3`, with the capacity `2` written as the payload `false` instead of its
-- canonical binary code `false, true` (least significant bit first); the decoder reads the
-- missing most significant bit as `1`.
private def noncanonical : List Bool :=
  delimit (delimit (bitEncode (1 : ℕ)) ++ delimit [false]) ++
    bitEncode ((rows, 3, 3) : List (List (ℕ × ℕ)) × ℕ × ℕ)

private theorem noncanonical_decode :
    bitDecode (α := CapacityAssignmentInstance) noncanonical = some budget3 := by
  decide

example : noncanonical ≠ bitEncode budget3 := by
  decide

private theorem noncanonical_accepted : capacityAssignmentDec noncanonical = true := by
  rw [← budget3_accepted]
  simp only [capacityAssignmentDec, noncanonical_decode, bitDecode_bitEncode]

-- The capacity list `[2, 2]`, with `2` written once as its canonical code `false, true` and once
-- as `false`: the two payloads differ, but they decode to the same number, so the capacities
-- repeat and the instance is malformed.
private def repeated : List Bool :=
  delimit (delimit (bitEncode (2 : ℕ)) ++ delimit [false]) ++
    bitEncode ((rows, 3, 3) : List (List (ℕ × ℕ)) × ℕ × ℕ)

private theorem repeated_decode :
    bitDecode (α := CapacityAssignmentInstance) repeated = some ([2, 2], rows, 3, 3) := by
  decide

private theorem repeated_rejected : capacityAssignmentDec repeated = false := by
  classical
  simp only [capacityAssignmentDec, repeated_decode, decide_eq_false_iff_not, not_and]
  intro hw
  exact absurd hw.1 (by decide)

-- The verifier of NP membership accepts a short certificate exactly on the yes-instances. Adapted
-- from the last example of `CSLibExtTest/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode budget3).length ∧
      R (bitEncode budget3, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval noncanonical.length ∧ R (noncanonical, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode budget2).length →
      R (bitEncode budget2, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval repeated.length → R (repeated, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := capacityAssignment_mem_NP
  refine ⟨p, R, hR, (h _).mp budget3_accepted, (h _).mp noncanonical_accepted, fun w hw => ?_,
    fun w hw => ?_⟩
  · cases hr : R (bitEncode budget2, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [budget2_rejected] at ha
      contradiction
  · cases hr : R (repeated, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [repeated_rejected] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.CapacityAssignmentMemNP
