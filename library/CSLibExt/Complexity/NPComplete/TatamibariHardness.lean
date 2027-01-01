/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Emit
public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.DenseSATInNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-!
# SAT reduces to TATAMIBARI

Use the dense CNF reduction and the uniform padding for partial grid graphs.
The resulting bit matrix determines a grid of horizontal clues. The two
directions of the puzzle proof use different descriptions of the same board.
Any tiling induces separated cuts and hence a consistent valuation. A satisfying
valuation selects local sets of cuts that join to give a tiling.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari

open BitstringEncoding Cslib.Complexity Cslib.Complexity.DenseSAT Block
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open DominatingSetPartialGrid.PadDense DominatingSetPartialGrid.Construction

/-- On every bit string the padded dense SAT reduction produces a Tatamibari
instance with the same decision, including when no clause is decoded. -/
theorem emit_correct (w : List Bool) :
    denseSatDec w = tatamibariDec (emit (padDense w)) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, tatamibariDec, emit, bitDecode_bitEncode, decide_eq_true_eq]
  change (∃ a, cnfSat (decodeCNF w) a) ↔ _
  by_cases h : decodeCNF w = []
  · have hp : padDense w = [] := by simp [padDense, h]
    rw [hp, h]
    have e := matrix_iff (φ := []) (n := 0) (bit := matrixBit []) (by simp)
      (by simp [paddedBits])
    exact ⟨fun hsat => ⟨e.1, e.2.mpr hsat⟩, fun hs => e.2.mp hs.2⟩
  · have hp : padDense w = List.replicate (w.length / 2) true ++ false ::
        (List.replicate (decodeCNF w).length true ++ false ::
          paddedBits (w.length / 2) (decodeCNF w)) := by
      simp [padDense, h]
    rw [hp]
    simp only [frameMatrix_eq, firstFrame_delimit, afterFrame_delimit, List.length_replicate]
    have e := matrix_iff (decodeCNF_clause_length_le w)
      (matrixBit_eq (w.length / 2) (decodeCNF w).length (paddedBits (w.length / 2) (decodeCNF w)))
    exact ⟨fun hsat => ⟨e.1, e.2.mpr hsat⟩, fun hs => e.2.mp hs.2⟩

/-- **SAT reduces to TATAMIBARI.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Adler, Bosboom, Demaine, Demaine, Liu and Lynch (2020). -/
public theorem satDec_polyManyOneRed_tatamibari :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec tatamibariDec :=
  Karp.satDec_polyManyOneRed_sat3Dec.trans
    ((CookLevin.Hardness.denseSatDec_npHard Karp.sat3Dec Karp.sat3Dec_npComplete.1).trans
      ⟨emit ∘ padDense, isPolyTime_padDense.comp emit_poly, emit_correct⟩)

end MetaMathlibExt.Complexity.NPComplete.Tatamibari
