/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespanMemNP

/-!
# UNIT-TIME DEDICATED-PROCESSOR SCHEDULING NP membership tests

The tests take the verifier that NP membership provides and show that it accepts a short
certificate for an instance whose two tasks use different processors and fit within the bound
`1`, and rejects every short certificate for an instance whose two tasks share a processor and so
need the bound `2`. The two instances and their proofs of feasibility and infeasibility are copied
from the tests of `CSLibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespanDefs`, and the last
example is adapted from the last example of the tests of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitDedicatedProcessorMakespanMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespan

-- Two processors; task `0` needs processor `0`, task `1` needs the set `f`; bound `K`.
private abbrev two (f : List ℕ) (K : ℕ) : UnitDedicatedProcessorInstance := (2, [[0], f], K)

-- The tasks of `two [1] 1` use different processors and both run at `0`.
private theorem apart_accepted :
    unitDedicatedProcessorMakespanDec (bitEncode (two [1] 1)) = true := by
  have hw : WellFormed (two [1] 1) := by unfold WellFormed; decide
  have hf : UnitDedicatedProcessorMakespanFeasible (two [1] 1) :=
    ⟨fun _ => 0, by decide, by decide⟩
  simp [unitDedicatedProcessorMakespanDec, bitDecode_bitEncode, hw, hf]

-- The tasks of `two [0, 1] 1` share processor `0`, so they cannot both run at `0`.
private theorem shared_rejected :
    unitDedicatedProcessorMakespanDec (bitEncode (two [0, 1] 1)) = false := by
  have hf : ¬ UnitDedicatedProcessorMakespanFeasible (two [0, 1] 1) := by
    rintro ⟨s, hK, hd⟩
    have d := hd ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ⟨0, by simp, by simp⟩
    have e0 := hK ⟨0, by decide⟩
    have e1 := hK ⟨1, by decide⟩
    change s _ + 1 ≤ 1 at e0 e1
    omega
  simp [unitDedicatedProcessorMakespanDec, bitDecode_bitEncode, hf]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (two [1] 1)).length ∧
      R (bitEncode (two [1] 1), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (two [0, 1] 1)).length →
      R (bitEncode (two [0, 1] 1), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := unitDedicatedProcessorMakespan_mem_NP
  refine ⟨p, R, hR, (h _).mp apart_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (two [0, 1] 1), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [shared_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.UnitDedicatedProcessorMakespanMemNP
