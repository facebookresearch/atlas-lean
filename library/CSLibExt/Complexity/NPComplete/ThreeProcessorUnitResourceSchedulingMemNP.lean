/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitResourceSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# RESOURCE CONSTRAINED SCHEDULING with three processors and unit resources belongs to NP

This module proves `threeProcessorUnitResourceScheduling_mem_NP`. The problem keeps the instances,
the encoding and the question of RESOURCE CONSTRAINED SCHEDULING and adds two conditions to its
well-formedness: there are `m = 3` processors, and every resource bound is `1`. So it accepts a bit
string exactly when RESOURCE CONSTRAINED SCHEDULING accepts it and a polynomial-time test of the
two conditions passes on it (`dec_eq`). RESOURCE CONSTRAINED SCHEDULING belongs to NP
(`ResourceConstrainedScheduling.resourceConstrainedScheduling_mem_NP`), and its verifier together
with the test is a verifier for this problem.

The test (`restrictionCheck`) reads a bit string `x` with the frame splitters `firstFrame` and
`afterFrame` of `Cslib.Complexity.PolynomialEncoding.FrameLoop`. It asks that `firstFrame x` has
the value `3` and that `firstFrame (afterFrame (afterFrame x))` is a sequence of frames, each with
the value `1`, where the value of a bit string is the natural number that `Computability.decodeNat`
reads from it (`polyNatEq`, `polyAllF`). When `x` decodes to an instance, these two bit strings
decode to its number of processors and to its list of bounds, so the test passes exactly when these
meet the two conditions (`restrictionCheck_eq`). Adding the test to the verifier follows the proof
that 3-SAT WITH BOUNDED OCCURRENCES belongs to NP,
`MetaMathlibExt.Complexity.NPComplete.BoundedOccurrenceThreeSat.boundedOccurrenceThreeSat_mem_NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitResourceScheduling

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open ResourceConstrainedScheduling (ResourceConstrainedSchedulingInstance
  resourceConstrainedSchedulingDec resourceConstrainedScheduling_mem_NP)

-- `firstFrame x` has the value `3`, and `firstFrame (afterFrame (afterFrame x))` is a sequence of
-- frames, each with the value `1`: for an instance, three processors and unit bounds.
private def restrictionCheck (x : List Bool) : Bool :=
  decide (decodeNat (firstFrame x) = 3) &&
    allF (fun c b => decide (decodeNat b = decodeNat c)) (encodeNat 1)
      (firstFrame (afterFrame (afterFrame x)))

private theorem isPolyTime_restrictionCheck : IsPolyTime restrictionCheck := by
  have hm : IsPolyTime fun x => decide (decodeNat (firstFrame x) = 3) := by
    simpa using polyNatEq polyFirstFrame (polyConst (encodeNat 3))
  have hB := polyAllF (P := fun c b => decide (decodeNat b = decodeNat c))
    (polyNatEq polyAfterFrame polyFirstFrame) (polyConst (encodeNat 1))
    (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame))
  exact IsPolyTime.combine (· && ·) hm hB

-- On an input that decodes to an instance, the test says that the instance has three processors
-- and unit bounds.
private theorem restrictionCheck_eq {x : List Bool} {i : ResourceConstrainedSchedulingInstance}
    (h : bitDecode x = some i) :
    restrictionCheck x = decide (i.1 = 3 ∧ ∀ b ∈ i.2.2.1, b = 1) := by
  obtain ⟨m, r, B, rows, D⟩ := i
  obtain ⟨hm, h₁⟩ := decode_pair_fields h
  obtain ⟨-, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hB, -⟩ := decode_pair_fields h₂
  have hall := allF_decode (P := fun c b => decide (decodeNat b = decodeNat c))
    (c := encodeNat 1) (Q := fun b => decide (b = 1)) hB fun q b hq => by
      simp [← Option.some.inj hq]
  rw [restrictionCheck, Option.some.inj hm, hall, Bool.eq_iff_iff]
  simp [List.all_eq_true]

-- On every input, the problem is RESOURCE CONSTRAINED SCHEDULING together with the test.
private theorem dec_eq (x : List Bool) :
    threeProcessorUnitResourceSchedulingDec x =
      (resourceConstrainedSchedulingDec x && restrictionCheck x) := by
  unfold threeProcessorUnitResourceSchedulingDec resourceConstrainedSchedulingDec
  cases hx : bitDecode (α := ResourceConstrainedSchedulingInstance) x with
  | none => rfl
  | some i =>
    dsimp only
    rw [restrictionCheck_eq hx, Bool.eq_iff_iff, Bool.and_eq_true]
    simp only [decide_eq_true_eq]
    rw [WellFormed]
    tauto

/-- **RESOURCE CONSTRAINED SCHEDULING belongs to NP for three processors and unit resources.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeProcessorUnitResourceScheduling_mem_NP :
    threeProcessorUnitResourceSchedulingDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, hiff⟩ := resourceConstrainedScheduling_mem_NP
  refine ⟨p, fun q => R q && restrictionCheck q.1,
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyCombinePair hR
      (Cslib.Complexity.isPolyTime_fst.comp isPolyTime_restrictionCheck), fun x => ?_⟩
  simp only [dec_eq, Bool.and_eq_true, hiff x, ← and_assoc, exists_and_right]

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitResourceScheduling
