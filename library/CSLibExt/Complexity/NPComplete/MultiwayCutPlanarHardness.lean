/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarHardness.Emitter

/-! # SAT reduces to multiway cut on planar graphs

Each column carries the value of a literal. Each row accumulates the disjunction of the
literals present in a clause. Terminal wheels realize these two signals and their interaction
in a straight-line drawing. A private subdivision for each unit of weight makes the graph simple.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar

open Cslib.Complexity Cslib.Complexity.DenseSAT MetaMathlibExt.BitstringEncoding
open DominatingSetPartialGrid.PadDense DominatingSetPartialGrid.Construction ArrayCut

private theorem denseReduction : PolyManyOneRed denseSatDec multiwayCutPlanarDec := by
  classical
  refine ⟨emit ∘ padDense, isPolyTime_padDense.comp poly_emit, fun w => ?_⟩
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, multiwayCutPlanarDec, Function.comp_apply, decide_eq_true_eq]
  change (∃ a, cnfSat (decodeCNF w) a) ↔ _
  by_cases h : (decodeCNF w).isEmpty = true
  · have ht : emit (padDense w) = bitEncode trivialCut := by simp [padDense, h, emit]
    rw [ht, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨fun _ => trivialCut_yes, fun _ => ⟨[], by simp [cnfSat, List.isEmpty_iff.mp h]⟩⟩
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (Bool.eq_false_iff.mpr h)
    have ht : emit (padDense w) = bitEncode
        (Board.mk (decodeCNF w).length (w.length / 2)
          (paddedBits (w.length / 2) (decodeCNF w))).output := by
      simp [padDense, h, emit_padded]
    rw [ht, bitDecode_bitEncode, decide_eq_true_eq, Board.correct _ hm hn]
    exact (wired_iff hn (decodeCNF_clause_length_le w)).symm

/-- **SAT reduces to MULTIWAY CUT ON PLANAR GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Dahlhaus, Johnson, Papadimitriou, Seymour and Yannakakis
(1994); Johnson, Martin, Pandey, Paulusma, Smith and van Leeuwen (2024), Theorem 1.1. -/
public theorem satDec_polyManyOneRed_multiwayCutPlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiwayCutPlanarDec :=
  Karp.satDec_polyManyOneRed_sat3Dec.trans
    ((CookLevin.Hardness.denseSatDec_npHard Karp.sat3Dec Karp.sat3Dec_npComplete.1).trans
      denseReduction)

end MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar
