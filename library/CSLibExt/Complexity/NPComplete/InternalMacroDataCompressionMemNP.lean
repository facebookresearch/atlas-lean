/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MacroDataCompressionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Internal macro data compression belongs to NP

We use the uniform chunk verifier from `InternalMacroDataCompressionFixedPointerCost`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.InternalMacroDataCompression

open ExternalMacroDataCompression (ExternalMacroDataCompressionInstance WellFormed)

open Classical in
/-- INTERNAL MACRO DATA COMPRESSION as a decision problem over bitstrings. -/
noncomputable def internalMacroDataCompressionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ExternalMacroDataCompressionInstance) x with
  | some i => decide (WellFormed i ∧ InternalMacroDataCompressionFeasible i)
  | none => false

open InternalMacroDataCompressionFixedPointerCost
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Computability (decodeNat)

/-- **INTERNAL MACRO DATA COMPRESSION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem internalMacroDataCompression_mem_NP :
    internalMacroDataCompressionDec ∈ Cslib.Complexity.NP := by
  classical
  have hc : PolyCanonical ExternalMacroDataCompressionInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd : PolyDecodable ExternalMacroDataCompressionInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  let parse := bitDecode (α := ExternalMacroDataCompressionInstance)
  let readCost := fun x => (parse x).elim 0 fun i => i.2.2.1
  let triple := fun x => (parse x).elim (0, [], 0) fun i => (i.1, i.2.1, i.2.2.2)
  have hCost : IsPolyTime readCost := PolyRaw.decodeElim hc hd
    ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst) 0
  have hTriple : IsPolyTime triple := PolyRaw.decodeElim hc hd
    (PolyRaw.fst.pair ((PolyRaw.snd.comp PolyRaw.fst).pair
      ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd))) (0, [], 0)
  -- The empty bit string is not a triple. Use it to reject failed parses and zero costs.
  let f := fun x => if decide (0 < readCost x) then bitEncode (triple x) else []
  have hpos : IsPolyTime fun x => decide (0 < readCost x) :=
    (((PolyRaw.const 0).pair (PolyRaw.of_bits hCost)).comp PolyRaw.natLt).isPolyTime
  have hf : IsPolyTime f := polyIte hpos (hTriple.comp polyEncode) (polyConst [])
  have he : internalMacroDataCompressionDec = fun x =>
      internalMacroDataCompressionFixedPointerCostDec
        (decodeNat (bitEncode (readCost x))) (f x) := by
    funext x
    cases hx : bitDecode (α := ExternalMacroDataCompressionInstance) x with
    | none =>
      simp only [internalMacroDataCompressionDec, hx, f, readCost, parse, Option.elim_none]
      rfl
    | some i =>
      obtain ⟨k, s, h, B⟩ := i
      by_cases hh : 0 < h
      · simp [internalMacroDataCompressionDec, internalMacroDataCompressionFixedPointerCostDec,
          f, readCost, triple, parse, hx, hh, withCost]
      · simp [internalMacroDataCompressionDec, WellFormed, f, readCost, parse, hx, hh]
        rfl
  rw [he]
  apply mem_NP_of_polyTime_cost (hCost.comp polyEncode) hf
  intro x i hi
  by_cases hh : 0 < readCost x
  · simpa using hh
  · simp [f, hh] at hi
    contradiction

end MetaMathlibExt.Complexity.NPComplete.InternalMacroDataCompression
