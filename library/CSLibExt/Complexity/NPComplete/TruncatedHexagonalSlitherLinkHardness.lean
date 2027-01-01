/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ExactHittingSetSatDecPolyManyOneRedExactHittingSet
public import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Snake
public import CSLibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink.Compiler
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to truncated hexagonal Slither Link

Reduce via exact hitting set. Each row of the incidence matrix counts the selected columns
meeting it, starting at zero and ending at one. On the board, triangle clues force horizontal
passages in the working region. A detour through the third flag of a triangle represents a bit.
Dodecagon clues test staggered sums of these bits, enough both to cross two signals and to add
without overflow. A return path joins the horizontal runs into a single cycle.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

open ExactHittingSet BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

/-- Compile exact hitting set into clue grids. Failed decodings and malformed instances
map to the empty board, which fails the positive-height requirement. -/
def reduceHitting (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := ExactHittingSetInstance) x).elim
    (([], []) : TruncatedHexagonalSlitherLinkInstance)
    (fun a => if valid a then board a else ([], [])))

private theorem time : IsPolyTime reduceHitting := by
  have hc := polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_list polyCanonical_nat))
  have hd := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  exact (PolyRaw.decodeElim hc hd (valid_poly.ite board_poly (.const ([], []))) ([], [])).comp
    polyEncode

/-- **Correctness on all bit strings.** The generated puzzle has the same decision as
its exact hitting set input, even if the string is not a canonical encoding. -/
theorem reduceHitting_correct (x : List Bool) :
    exactHittingSetDec x = truncatedHexagonalSlitherLinkDec (reduceHitting x) := by
  classical
  have empty : ¬WellFormed ([], []) := by simp [WellFormed, height]
  unfold exactHittingSetDec truncatedHexagonalSlitherLinkDec reduceHitting
  rw [bitDecode_bitEncode]
  cases h : bitDecode (α := ExactHittingSetInstance) x with
  | none => simp [empty]
  | some a =>
    by_cases ha : ExactHittingSet.WellFormed a
    · simp [valid_iff, ha, board_wellFormed, board_feasible_iff a ha]
    · simp [valid_iff, ha, empty]

/-- **SAT reduces to TRUNCATED HEXAGONAL SLITHER LINK.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Kölker (2012), Theorem 1. -/
public theorem satDec_polyManyOneRed_truncatedHexagonalSlitherLink :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec truncatedHexagonalSlitherLinkDec :=
  satDec_polyManyOneRed_exactHittingSet.trans ⟨reduceHitting, time, reduceHitting_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
