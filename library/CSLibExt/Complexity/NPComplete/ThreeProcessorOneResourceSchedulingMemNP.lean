/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorOneResourceSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# RESOURCE CONSTRAINED SCHEDULING with one resource and three processors belongs to NP

This module proves `threeProcessorOneResourceScheduling_mem_NP`. The problem decodes the same
instances as RESOURCE CONSTRAINED SCHEDULING
(`ResourceConstrainedScheduling.resourceConstrainedSchedulingDec`) and asks the same question;
its well-formedness only adds that the instance has `3` processors and `1` resource. So on every
bit string it answers yes exactly when RESOURCE CONSTRAINED SCHEDULING answers yes and the first
two numbers of the bit string, the numbers of processors and of resources, have the values `3`
and `1` (`threeDec_eq`).

`sizesCheck` tests those two values on the raw bit string: it splits off the first two frames
with `Cslib.Complexity.PolynomialEncoding.FrameLoop.firstFrame` and `afterFrame`, and compares
the values that `Computability.decodeNat` gives their payloads with `3` and `1`
(`Cslib.Complexity.PolynomialEncoding.FrameLoop.polyNatEq`). The verifier accepts an instance
and a certificate when the verifier that
`ResourceConstrainedScheduling.resourceConstrainedScheduling_mem_NP` provides accepts them and
`sizesCheck` passes on the instance; the certificates and their length bound are those of RESOURCE
CONSTRAINED SCHEDULING.

The step from the parent problem to its restriction follows
`CSLibExt.Complexity.NPComplete.BoundedOccurrenceThreeSat`, read as a model: there too the problem
is a problem in NP together with a polynomial-time test of the input, and the proof of
`boundedOccurrenceThreeSat_mem_NP` joins the test to the verifier of that problem with
`Cslib.Complexity.PolynomialEncoding.StreamScan.polyCombinePair`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceScheduling

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyCombinePair)
open ResourceConstrainedScheduling (ResourceConstrainedSchedulingInstance
  resourceConstrainedSchedulingDec resourceConstrainedScheduling_mem_NP)

/-! ### The numbers of processors and of resources on the raw input -/

/-- Whether `decodeNat (firstFrame x) = 3` and `decodeNat (firstFrame (afterFrame x)) = 1`: the
payloads of the first two frames of the bit string `x` have the binary values `3` and `1`, an
incomplete frame giving its payload bits up to the end of `x`. If `x` decodes to an instance, these
are its numbers of processors and of resources (`sizesCheck_of_decode`); if `x` does not decode,
the problem rejects `x` whatever the check returns (`threeDec_eq`). -/
private def sizesCheck (x : List Bool) : Bool :=
  decide (decodeNat (firstFrame x) = 3) && decide (decodeNat (firstFrame (afterFrame x)) = 1)

private theorem isPolyTime_sizesCheck : IsPolyTime sizesCheck := by
  have hm := polyNatEq polyFirstFrame (isPolyTime_const (encodeNat 3))
  have hr := polyNatEq (polyAfterFrame.comp polyFirstFrame) (isPolyTime_const (encodeNat 1))
  simp only [decode_encodeNat, Function.comp_apply] at hm hr
  exact IsPolyTime.combine (· && ·) hm hr

/-- If the bit string `x` decodes to the instance `i`, then `sizesCheck x` holds exactly when `i`
has `3` processors and `1` resource: `sizesCheck x = (decide (i.1 = 3) && decide (i.2.1 = 1))`. -/
private theorem sizesCheck_of_decode {x : List Bool} {i : ResourceConstrainedSchedulingInstance}
    (hx : bitDecode x = some i) : sizesCheck x = (decide (i.1 = 3) && decide (i.2.1 = 1)) := by
  obtain ⟨m, r, rest⟩ := i
  obtain ⟨hm, htail⟩ := decode_pair_fields hx
  obtain ⟨hr, -⟩ := decode_pair_fields htail
  have hm' : decodeNat (firstFrame x) = m := Option.some.inj hm
  have hr' : decodeNat (firstFrame (afterFrame x)) = r := Option.some.inj hr
  rw [sizesCheck, hm', hr']

/-! ### The problem is RESOURCE CONSTRAINED SCHEDULING together with the check -/

/-- On every bit string `x`, the problem answers yes exactly when RESOURCE CONSTRAINED SCHEDULING
answers yes on `x` and `sizesCheck x` holds. -/
private theorem threeDec_eq (x : List Bool) :
    threeProcessorOneResourceSchedulingDec x =
      (resourceConstrainedSchedulingDec x && sizesCheck x) := by
  unfold threeProcessorOneResourceSchedulingDec resourceConstrainedSchedulingDec
  cases hx : bitDecode (α := ResourceConstrainedSchedulingInstance) x with
  | none => rfl
  | some i =>
    rw [sizesCheck_of_decode hx, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    unfold WellFormed
    tauto

/-- **RESOURCE CONSTRAINED SCHEDULING belongs to NP for one resource and three processors.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeProcessorOneResourceScheduling_mem_NP :
    threeProcessorOneResourceSchedulingDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, hiff⟩ := resourceConstrainedScheduling_mem_NP
  refine ⟨p, fun q => R q && sizesCheck q.1,
    polyCombinePair hR (isPolyTime_fst.comp isPolyTime_sizesCheck), fun x => ?_⟩
  -- The check reads only the instance: it passes for every certificate or for none.
  cases hs : sizesCheck x
  · simp [threeDec_eq, hs]
  · simpa [threeDec_eq, hs] using hiff x

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceScheduling
