/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.StripPackingDefs
import CSLibExt.Complexity.NPComplete.PackingSquaresIntoSquareHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to strip packing

`MetaMathlibExt.Complexity.NPComplete.StripPacking.satDec_polyManyOneRed_stripPacking`
composes the reduction to packing squares in a square with the map that uses each side
length as both rectangle dimensions and the container side as both strip bounds.
Undecodable inputs and containers of side zero map to a malformed rectangle.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979),
STRIP PACKING (axis-aligned, no rotations).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StripPacking

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open PackingSquaresIntoSquare (PackingSquaresIntoSquareInstance toStripPacking
  packingSquaresIntoSquareDec satDec_polyManyOneRed_packingSquaresIntoSquare)

private def rejected : StripPackingInstance := ([(0, 0)], 0, 0)

private def convertSquares (i : PackingSquaresIntoSquareInstance) : StripPackingInstance :=
  if decide (0 < i.2) then toStripPacking i else rejected

private theorem polyConvertSquares : PolyRaw convertSquares := by
  have hside : PolyRaw (fun i : PackingSquaresIntoSquareInstance => i.2) := PolyRaw.snd
  have hitems : PolyRaw (fun i : PackingSquaresIntoSquareInstance =>
      i.1.map fun a => (a, a)) :=
    PolyRaw.listMap (f := fun _ a => (a, a)) PolyRaw.fst (PolyRaw.snd.pair PolyRaw.snd)
  exact PolyRaw.ite (((PolyRaw.const 0).pair hside).comp PolyRaw.natLt)
    (hitems.pair (hside.pair hside)) (PolyRaw.const rejected)

private theorem squaresReduction :
    Cslib.Complexity.PolyManyOneRed packingSquaresIntoSquareDec stripPackingDec := by
  have hc := polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat
  have hd := polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat
  have h := PolyRaw.decodeElim hc hd polyConvertSquares rejected
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have hr : ¬ WellFormed rejected := by simp [WellFormed, rejected]
  have strip_iff (j : StripPackingInstance) :
      stripPackingDec (bitEncode j) = true ↔ WellFormed j ∧ StripPackingFeasible j := by
    simp [stripPackingDec]
  rw [Bool.eq_iff_iff, Function.comp_apply, strip_iff]
  unfold packingSquaresIntoSquareDec
  cases hx : bitDecode (α := PackingSquaresIntoSquareInstance) x with
  | none => simp [hr]
  | some i =>
    simp only [Option.elim_some, decide_eq_true_eq]
    by_cases hs : 0 < i.2
    · simp [convertSquares, hs, PackingSquaresIntoSquare.WellFormed, WellFormed,
        PackingSquaresIntoSquare.PackingSquaresIntoSquareFeasible, toStripPacking]
    · simp [convertSquares, hs, PackingSquaresIntoSquare.WellFormed, hr]

/-- **SAT reduces to STRIP PACKING.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), STRIP PACKING (axis-aligned, no rotations). -/
public theorem satDec_polyManyOneRed_stripPacking :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec stripPackingDec
    := by
  exact satDec_polyManyOneRed_packingSquaresIntoSquare.trans squaresReduction

end MetaMathlibExt.Complexity.NPComplete.StripPacking
