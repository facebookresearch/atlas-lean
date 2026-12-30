/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognitionMemNP
import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Drawing
import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Encoding
import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Selector
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Hardness of unit multiple interval recognition

Reduce monotone triples to a switch network. The private stars reserve all but one or two
pieces at each vertex, independently of the fixed multiplicity.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition

open Switch BitstringEncoding
open MonotoneThreeSat (monotoneThreeSatDec MonotoneThreeSatFeasible)
open Cslib.Complexity.PolynomialEncoding

private theorem correct (d : ℕ) (hd : 2 ≤ d) (a : Source) :
    (MonotoneThreeSat.WellFormed a ∧ MonotoneThreeSatFeasible a) ↔
      WellFormed (output d a) ∧ UnitMultipleIntervalRecognitionFeasible d (output d a) := by
  rw [output_spec]
  refine and_congr_right fun h => ?_
  rw [← source_iff a h]
  constructor
  · intro hv
    obtain ⟨D⟩ := realize hv
    exact extend _ d hd D
  · rintro ⟨D⟩
    obtain ⟨D'⟩ := strip _ d hd D
    exact extract D'

/-- **SAT reduces to UNIT d-INTERVAL GRAPH RECOGNITION for every fixed `d ≥ 2`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Ardévol Martínez, Rizzi, Sikora and Vialette (2025),
Corollary 21. -/
public theorem satDec_polyManyOneRed_unitMultipleIntervalRecognition (d : ℕ) (_hd : 2 ≤ d) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (unitMultipleIntervalRecognitionDec d) := by
  refine Cslib.Complexity.PolyManyOneRed.trans (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨fun x => bitEncode ((bitDecode (α := Source) x).elim reject (output d)),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
          (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
            FrameLoop.polyDecodable_bool))))
        (poly_output d) reject).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := Source) x with
  | none =>
    simp [monotoneThreeSatDec, unitMultipleIntervalRecognitionDec, hx, bitDecode_bitEncode,
      reject, WellFormed, BalancedTwoIntervalGraphRecognition.WellFormed]
  | some a =>
    simp only [monotoneThreeSatDec, unitMultipleIntervalRecognitionDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (correct d _hd a)

end MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition
