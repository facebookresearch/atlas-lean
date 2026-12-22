/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TimetableDesignMemNP

/-!
# TIMETABLE DESIGN NP membership tests

The tests decide a feasible instance, a well-formed infeasible instance and a malformed instance,
and they extract the verifier that NP membership provides: it accepts a short certificate for the
feasible instance and rejects every short certificate for the other two. The instances
`single 1` and `single 2`, with the timetable of `single 1` and the infeasibility proof of
`single 2`, and the malformed instance with an available hour outside `H`, are copied from the
`TimetableDesignDefs` tests; the decision proofs on encodings and the verifier extraction follow
the `ConjunctiveBooleanQueryMemNP` tests.
-/

namespace CSLibExtTest.Complexity.NPComplete.TimetableDesignMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TimetableDesign

/-- One period, one craftsman and one task, both available in period `0`; the craftsman must
work `r` periods on the task. -/
private abbrev single (r : ℕ) : TimetableDesignInstance := (1, 1, 1, [[0]], [[0]], [[r]])

/-- The craftsman works on the task in period `0`. -/
private theorem single_one_accepted : timetableDesignDec (bitEncode (single 1)) = true := by
  have hw : WellFormed (single 1) := by unfold WellFormed; decide
  have hf : TimetableDesignFeasible (single 1) :=
    ⟨fun _ _ _ => true, by decide, by decide, by decide, by decide⟩
  simp [timetableDesignDec, bitDecode_bitEncode, hw, hf]

/-- Two required periods cannot fit in a single period. -/
private theorem single_two_rejected : timetableDesignDec (bitEncode (single 2)) = false := by
  have hn : ¬ TimetableDesignFeasible (single 2) := by
    rintro ⟨f, -, -, -, hR⟩
    have h := hR ⟨0, by decide⟩ ⟨0, by decide⟩
    have hle := Finset.card_le_univ
      (Finset.univ.filter fun h => f ⟨0, by decide⟩ ⟨0, by decide⟩ h = true)
    change _ ≤ Fintype.card (Fin 1) at hle
    change _ = 2 at h
    rw [Fintype.card_fin] at hle
    omega
  simp [timetableDesignDec, bitDecode_bitEncode, hn]

/-- An available hour outside `H` makes the instance malformed. -/
private abbrev outside : TimetableDesignInstance := (1, 1, 1, [[0, 5]], [[0]], [[1]])

private theorem outside_rejected : timetableDesignDec (bitEncode outside) = false := by
  have hw : ¬ WellFormed outside := by unfold WellFormed; decide
  simp [timetableDesignDec, bitDecode_bitEncode, hw]

/-- The verifier that NP membership provides accepts a short certificate for `single 1` and
rejects every short certificate for `single 2` and for the malformed instance. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (single 1)).length ∧
      R (bitEncode (single 1), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (single 2)).length →
      R (bitEncode (single 2), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode outside).length →
      R (bitEncode outside, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := timetableDesign_mem_NP
  refine ⟨p, R, hR, (h _).mp single_one_accepted, fun w hw => ?_, fun w hw => ?_⟩
  · cases hr : R (bitEncode (single 2), w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [single_two_rejected] at ha
      contradiction
  · cases hr : R (bitEncode outside, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [outside_rejected] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.TimetableDesignMemNP
