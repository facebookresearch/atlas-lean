/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChromaticNumberLineGraphsHardness
import CSLibExt.Complexity.NPComplete.ColoringK4ClawDiamondFreeHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for SAT to GRAPH K-COLORABILITY on (K_4, claw, diamond)-free graphs

The empty conjunction must give a yes-instance, and both a conjunction with an empty clause and a
truncated input must give no-instances. The no-instances of `exists_triangleFree_cubic` are cubic
graphs without triangles whose edges cannot be colored with three colors. The list `linePairs` is
evaluated on three small edge lists.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.ColoringK4ClawDiamondFree

-- A path with three edges, a triangle, and two disjoint edges. The entries of a pair are positions
-- in the list, and an endpoint counts on either side of an edge.
example : ChromaticNumberLineGraphs.linePairs [(0, 1), (1, 2), (2, 3)] = [(0, 1), (1, 2)] ∧
    ChromaticNumberLineGraphs.linePairs [(0, 1), (2, 1), (0, 2)] = [(0, 1), (0, 2), (1, 2)] ∧
    ChromaticNumberLineGraphs.linePairs [(0, 1), (2, 3)] = [] := by
  decide

private theorem satDec_values : satDec (encodeCNF []) = true ∧ satDec (encodeCNF [[]]) = false ∧
    satDec [true] = false := by
  refine ⟨(satDec_encodeCNF _).mpr ⟨fun _ => false, by simp⟩, ?_,
    satDec_of_decodeCNF_eq_none (by decide)⟩
  rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  rintro ⟨v, hv⟩
  obtain ⟨_, _, hm, _⟩ := hv [] (by simp)
  exact List.not_mem_nil hm

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    coloringK4ClawDiamondFreeDec (f (encodeCNF [])) = true ∧
    coloringK4ClawDiamondFreeDec (f (encodeCNF [[]])) = false ∧
    coloringK4ClawDiamondFreeDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_coloringK4ClawDiamondFree
  exact ⟨f, hf, by simpa only [← h] using satDec_values⟩

example : ∃ i, CubicChromaticIndex.WellFormed i ∧ (CubicChromaticIndex.Graph i).CliqueFree 3 ∧
    ¬ CubicChromaticIndex.CubicChromaticIndexFeasible i := by
  obtain ⟨F, -, h⟩ := exists_triangleFree_cubic
  obtain ⟨hw, ht, hs⟩ := h [true]
  exact ⟨F [true], hw, ht, by simp [← hs, satDec_values]⟩

-- The hypothesis of `lineGraph_diamondFree` is needed: the line graph of a triangle with one more
-- edge at one of its vertices is the diamond.
example : ∃ G : SimpleGraph (Fin 4),
    ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}).IsIndContained G.lineGraph := by
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(2, 3), s(0, 2), s(1, 2)}
  let f : Fin 4 → Sym2 (Fin 4) := ![s(0, 1), s(2, 3), s(0, 2), s(1, 2)]
  have hf (i : Fin 4) : f i ∈ G.edgeSet := by fin_cases i <;> simp [f, G]
  refine ⟨G, ⟨⟨⟨fun i => ⟨f i, hf i⟩, fun i j h => ?_⟩, fun {i j} => ?_⟩⟩⟩
  · have hi : ∀ i j, f i = f j → i = j := by decide
    exact hi i j (congrArg Subtype.val h)
  · have hd : ∀ i j, (f i ≠ f j ∧ ∃ v, v ∈ f i ∧ v ∈ f j) ↔ i ≠ j ∧ s(i, j) ≠ s(0, 1) := by decide
    rw [SimpleGraph.deleteEdges_adj]
    exact (SimpleGraph.lineGraph_adj_iff_exists.trans (and_congr_left' Subtype.ext_iff.not)).trans
      (hd i j)
