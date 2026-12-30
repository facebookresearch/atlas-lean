/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetK33FreeDefs
import Mathlib.Data.Fin.VecNotation

/-! # Tests for the definitions of DOMINATING SET for K₃,₃-free graphs -/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetK33Free

open BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)
open DominatingSet (DominatingSetInstance DominatingSetFeasible Graph)

/-! `K₃,₃` with parts `{0, 1, 2}` and `{3, 4, 5}` is dominated by `{0, 3}`. The bound `2` makes it a
yes-instance of DOMINATING SET, but it is rejected here: its nine edges form a subdivision. -/

private abbrev k33 : DominatingSetInstance :=
  (6, [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)], 2)

private lemma k33_adj (i j : Fin 3) : (Graph k33).Adj (![0, 1, 2] i) (![3, 4, 5] j) := by
  revert i j
  simp only [Graph, edgeGraph, SimpleGraph.fromRel_adj]
  decide

private lemma hasK33Subdivision_k33 : HasK33Subdivision (Graph k33) :=
  ⟨![0, 1, 2], ![3, 4, 5], fun i j => (k33_adj i j).toWalk, by decide,
    fun i j => by simp [(k33_adj i j).ne], by simp⟩

example : DominatingSet.WellFormed k33 ∧ 0 < k33.2.2 ∧ k33.2.2 ≤ k33.1 := by
  unfold DominatingSet.WellFormed
  decide

example : DominatingSetFeasible k33 := by
  refine ⟨{0, 3}, by decide, ?_⟩
  simp only [Graph, edgeGraph, SimpleGraph.fromRel_adj]
  decide

example : dominatingSetK33FreeDec (bitEncode k33) = false := by
  have h : ¬ WellFormed k33 := fun h => h.2.1 hasK33Subdivision_k33
  simp [dominatingSetK33FreeDec, bitDecode_bitEncode, h]

/-! `K₅` with the bound `1` is accepted. It is not planar, but it has too few vertices for a
subdivision of `K₃,₃`. -/

private abbrev k5 : DominatingSetInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)], 1)

example : dominatingSetK33FreeDec (bitEncode k5) = true := by
  have hw : WellFormed k5 := by
    refine ⟨by unfold DominatingSet.WellFormed; decide, fun ⟨_, _, _, h, _⟩ => ?_, by decide⟩
    simpa using Fintype.card_le_of_injective _ h
  have hf : DominatingSetFeasible k5 := by
    refine ⟨{0}, by decide, ?_⟩
    simp only [Graph, edgeGraph, SimpleGraph.fromRel_adj]
    decide
  simp [dominatingSetK33FreeDec, bitDecode_bitEncode, hw, hf]

/-! One vertex does not dominate two isolated vertices, and the bound must be positive. -/

example : ¬ DominatingSetFeasible (2, [], 1) := by
  simp only [DominatingSetFeasible, Graph, edgeGraph, SimpleGraph.fromRel_adj]
  decide

example : ¬ WellFormed (1, [], 0) := fun h => absurd h.2.2.1 (by decide)

end MetaMathlibExt.Complexity.NPComplete.DominatingSetK33Free
