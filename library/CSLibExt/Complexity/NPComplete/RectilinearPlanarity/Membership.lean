/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawChecks
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.WitnessSize
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# NP membership for rectilinear planarity

Use an ill-formed instance for an undecodable input. A witness
that fails to decode is read as an empty list of sites. Only a
graph without listed edges can pass with this list.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- The bit-string verifier, defaulting to a self-loop instance on
input decoding failure and to no sites on witness decoding failure. -/
def verifyBits (v : List Bool × List Bool) :=
  verify ((bitDecode v.1).elim (0, [(0,0)]) id, (bitDecode v.2).elim [] id)

/-- The verifier on an input and a witness is polynomial-time. -/
theorem verifyBits_poly : IsPolyTime verifyBits := by
  have c := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have d := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyRaw (fun x => (bitDecode (α := RectilinearPlanarityInstance) x).elim
      (0, [(0,0)]) id) := PolyRaw.of_bits (PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list c))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list d))
    PolyRaw.id (0, [(0,0)]))
  have hw : PolyRaw (fun x => (bitDecode (α := List Sites) x).elim [] id) :=
    PolyRaw.of_bits (PolyRaw.decodeElim
    (polyCanonical_list (polyCanonical_prod c c))
    (polyDecodable_list (polyDecodable_prod d d)) PolyRaw.id [])
  exact (((PolyRaw.fst.comp hi).pair (PolyRaw.snd.comp hw)).comp verify_raw).isPolyTime

/-- RECTILINEAR PLANARITY TESTING is in NP for the bit-string language,
including rejection of undecodable and ill-formed inputs. -/
theorem memNP : rectilinearPlanarityDec ∈ NP := by
  obtain ⟨q,hq⟩ := short_witness
  refine ⟨q, verifyBits, verifyBits_poly, fun x => ?_⟩
  cases hd : bitDecode (α := RectilinearPlanarityInstance) x with
  | none => simp [rectilinearPlanarityDec, hd, verifyBits, verify, WellFormed]
  | some i =>
    simp only [rectilinearPlanarityDec, hd, decide_eq_true_eq, verifyBits,
      Option.elim_some, id_eq, verify]
    constructor
    · rintro ⟨hw,h⟩
      obtain ⟨w,hl,hc⟩ := hq x i hd hw h
      exact ⟨bitEncode w, hl, hw, by simpa using hc⟩
    · rintro ⟨w,_,hw,hc⟩
      exact ⟨hw, hw.feasible_iff.mpr hc.chart⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
