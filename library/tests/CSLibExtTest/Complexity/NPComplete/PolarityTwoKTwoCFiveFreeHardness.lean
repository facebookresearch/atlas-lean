/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PolarityTwoKTwoCFiveFreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT reduces to POLARITY OF (2K₂, C₅)-FREE GRAPHS: tests

One reduction map is tested on a satisfiable formula, on contradictory unit clauses and on
undecodable bit strings. The instances it writes are tested on small source graphs, and the
decision problem on rejected instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.PolarityTwoKTwoCFiveFreeHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete PolarityTwoKTwoCFiveFree
open Cslib.CookLevin Cslib.Complexity
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    polarityTwoKTwoCFiveFreeDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    polarityTwoKTwoCFiveFreeDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    ∀ x, decodeCNF x = none → polarityTwoKTwoCFiveFreeDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_polarityTwoKTwoCFiveFree
  refine ⟨f, hf, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]

example : NPHard polarityTwoKTwoCFiveFreeDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_polarityTwoKTwoCFiveFree

-- One source vertex: the gadget graph on `9` vertices has `3 + 2` edges.
example : (coEdges 1 9 []).length = 36 - 5 := by decide +kernel

-- Two source vertices joined by an edge: `2 * 5` edges in the diagonal blocks, `2 * 9` in the
-- other blocks and `6` between blocks.
example : (coEdges 2 36 [(0, 1)]).length = 630 - (10 + 18 + 6) := by decide +kernel

-- A source edge ties each of its ends to one row of its block, for equal colors only.
example : Joined [(0, 1)] ⟨0, 0, 0, 2⟩ ⟨0, 1, 0, 2⟩ := by decide

example : Joined [(0, 1)] ⟨0, 1, 1, 2⟩ ⟨1, 1, 0, 2⟩ := by decide

example : ¬Joined [(0, 1)] ⟨0, 0, 0, 2⟩ ⟨0, 1, 1, 2⟩ := by decide

example : ¬Joined [(0, 1)] ⟨0, 0, 0, 2⟩ ⟨0, 1, 0, 1⟩ := by decide

example : ¬Joined [] ⟨0, 0, 0, 2⟩ ⟨0, 1, 0, 2⟩ := by decide

-- A source graph with one edge is 3-colorable, so the complement of its gadget graph is polar.
example : PolarityTwoKTwoCFiveFreeFeasible (9 * (4 * 4), coEdges 4 (9 * (4 * 4)) [(0, 1)]) :=
  (feasible_coEdges (by decide) (by decide)).mpr
    ⟨fun a => if a = 0 then 0 else 1, by simp [Cslib.Complexity.Karp.ColProper]⟩

-- The complete graph on four vertices is not.
example : ¬PolarityTwoKTwoCFiveFreeFeasible (9 * (6 * 6), coEdges 6 (9 * (6 * 6))
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) := by
  rw [feasible_coEdges (by decide) (by decide)]
  rintro ⟨f, hf⟩
  simp only [Cslib.Complexity.Karp.ColProper, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true] at hf
  generalize f 0 = a, f 1 = b, f 2 = c, f 3 = d at hf
  revert a b c d
  decide

-- Two disjoint edges form a polar graph, but it is not an instance.
example : polarityTwoKTwoCFiveFreeDec
    (bitEncode ((4, [(0, 1), (2, 3)]) : PolarityTwoKTwoCFiveFreeInstance)) = false := by
  simp only [polarityTwoKTwoCFiveFreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, h, -⟩, -⟩
  refine h ⟨⟨⟨Sum.elim (fun i => ⟨i, by omega⟩) (fun i => ⟨i + 2, by omega⟩), by decide⟩, ?_⟩⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    Function.Embedding.coeFn_mk]
  rintro (x | x) (y | y) <;> fin_cases x <;> fin_cases y <;>
    simp [SimpleGraph.pathGraph_adj]

-- The cycle on five vertices is not an instance either.
example : polarityTwoKTwoCFiveFreeDec (bitEncode
    ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]) : PolarityTwoKTwoCFiveFreeInstance)) =
      false := by
  simp only [polarityTwoKTwoCFiveFreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, -, h⟩, -⟩
  refine h ⟨⟨Function.Embedding.refl (Fin 5), ?_⟩⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    Function.Embedding.refl_apply]
  intro x y
  fin_cases x <;> fin_cases y <;> decide

-- An edge listed in both orientations is malformed.
example : polarityTwoKTwoCFiveFreeDec
    (bitEncode ((2, [(0, 1), (1, 0)]) : PolarityTwoKTwoCFiveFreeInstance)) = false := by
  simp [polarityTwoKTwoCFiveFreeDec, WellFormed]

end CSLibExtTest.Complexity.NPComplete.PolarityTwoKTwoCFiveFreeHardness
