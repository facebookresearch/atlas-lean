/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.EncodedMesh
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawClauses
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.SignedClauses
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Reduction from monotone three-SAT

Check well-formedness before emitting the graph of the signed gates. Both failed
decoding and failed validation return a list containing the pair `(0,0)` with vertex
count zero, rejected by the target language.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

open Classical in
/-- Translate a valid monotone three-SAT instance to the graph of its
compiled gates, returning an ill-formed instance otherwise. -/
def translate (i : MonotoneThreeSat.MonotoneThreeSatInstance) :
    RectilinearPlanarityInstance :=
  if MonotoneThreeSat.WellFormed i then gateGraph (compileGates i.2) else (0, [(0,0)])

/-- Decode, translate, and encode. An undecodable input maps to the
same ill-formed instance as an invalid formula. -/
def reduceBits (x : List Bool) : List Bool :=
  bitEncode ((bitDecode x).elim (0, [(0,0)]) translate)

private theorem translate_raw : PolyRaw translate := by
  classical
  exact sourceTest.branch ((PolyRaw.snd.comp compileGates_raw).comp gateGraph_raw)
    (PolyRaw.const (0, [(0,0)]))

/-- The reduction runs in polynomial time on arbitrary bit strings. -/
theorem reduceBits_poly : ComplexityTheory.IsPolyTime reduceBits := by
  have c := polyCanonical_list (polyCanonical_list (polyCanonical_prod
    polyCanonical_nat polyCanonical_bool))
  have d := polyDecodable_list (polyDecodable_list (polyDecodable_prod
    polyDecodable_nat polyDecodable_bool))
  have h := PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat c)
    (polyDecodable_prod polyDecodable_nat d) translate_raw (0, [(0,0)])
  exact ComplexityTheory.IsPolyTime.comp h
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- The reduction preserves the Boolean answer on every string, including
rejection of decoding and validation failures. -/
theorem reduceBits_eq (x : List Bool) :
    MonotoneThreeSat.monotoneThreeSatDec x = rectilinearPlanarityDec (reduceBits x) := by
  apply Bool.eq_iff_iff.mpr
  have target (i : RectilinearPlanarityInstance) : rectilinearPlanarityDec (bitEncode i) = true ↔
      WellFormed i ∧ RectilinearPlanarityFeasible i := by simp [rectilinearPlanarityDec]
  unfold MonotoneThreeSat.monotoneThreeSatDec reduceBits
  rw [target]
  cases hd : bitDecode (α := MonotoneThreeSat.MonotoneThreeSatInstance) x with
  | none => simp [WellFormed]
  | some i =>
    by_cases hw : MonotoneThreeSat.WellFormed i
    · simp [translate, hw, gateGraph_iff, compileGates_iff hw]
    · simp [translate, hw, WellFormed]

/-- A polynomial-time many-one reduction from MONOTONE 3-SAT to
RECTILINEAR PLANARITY TESTING for their binary encodings. -/
theorem fromMonotone : Cslib.CookLevin.PolyManyOneRed
    MonotoneThreeSat.monotoneThreeSatDec rectilinearPlanarityDec :=
  ⟨reduceBits, reduceBits_poly, reduceBits_eq⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
