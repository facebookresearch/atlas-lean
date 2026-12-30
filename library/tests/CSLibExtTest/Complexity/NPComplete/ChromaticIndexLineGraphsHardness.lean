/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChromaticIndexLineGraphsHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT to CHROMATIC INDEX on line graphs
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode)
open MetaMathlibExt.Complexity.NPComplete
open EdgeColoring ChromaticIndexLineGraphs

-- A single edge has an edge coloring with one color, but none with an empty palette.
example : (edgeGraph 2 [(0, 1)]).lineGraph.Colorable 1 :=
  (edgeColoringFeasible_iff_colorable ⟨by decide, by decide⟩).mp
    ⟨[0], by decide, by decide, by decide⟩

example : ¬ (edgeGraph 2 [(0, 1)]).lineGraph.Colorable 0 := fun h => by
  obtain ⟨cs, hl, hK, -⟩ := (edgeColoringFeasible_iff_colorable ⟨by decide, by decide⟩).mpr h
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
  exact Nat.not_lt_zero _ (hK a (by simp))

-- EDGE COLORING has the same answers on line graphs.
example : Cslib.Complexity.PolyManyOneRed satDec edgeColoringDec :=
  satDec_polyManyOneRed_of_lineGraph fun i hi => by
    simp [edgeColoringDec, bitDecode_bitEncode, hi.1]

-- One polynomial-time map sends the empty conjunction to a yes-instance, and both a conjunction
-- with an empty clause and a truncated input to no-instances.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    chromaticIndexLineGraphsDec (f (encodeCNF [])) = true ∧
    chromaticIndexLineGraphsDec (f (encodeCNF [[]])) = false ∧
    chromaticIndexLineGraphsDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_chromaticIndexLineGraphs
  refine ⟨f, hf, ?_⟩
  simp only [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  exact ⟨⟨fun _ => false, by simp⟩, by simp [Cslib.Logic.LegacyPL.CNFSat],
    by simp [satDec_of_decodeCNF_eq_none (x := [true]) (by decide)]⟩
