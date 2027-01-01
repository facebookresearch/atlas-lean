/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PointSetEmbeddabilityHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.Karp.Clique

/-! # Tests for the reduction from SAT to PLANAR POINT-SET EMBEDDABILITY -/

namespace CSLibExtTest.Complexity.NPComplete.PointSetEmbeddabilityHardness

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.PointSetEmbeddability
open Cslib.Complexity.Karp Cslib.CookLevin

-- A header without adjacency bits, a truncated table, an extra adjacency bit, and a cover larger
-- than the graph all give the malformed instance.
example : reduce [] = bitEncode malformed := by decide
example : reduce (encodeKG 1 2 []) = bitEncode malformed := by decide
example : reduce (encodeKG 0 1 [false]) = bitEncode malformed := by decide
example : reduce (encodeKG 1 0 []) = bitEncode malformed := by decide

example : pointSetEmbeddabilityDec (bitEncode malformed) = false := by
  simp [pointSetEmbeddabilityDec, WellFormed, malformed]

-- Without edges only the hub is left.
example : reduce (encodeKG 0 1 []) =
    bitEncode (([], [((0, 0), (2, 0))]) : PointSetEmbeddabilityInstance) := by decide

-- One edge: the blocks of its two endpoints each hold one window with dents at offsets 1 and 4.
example : dents [(0, 1)] = [37, 40, 73, 76] := by decide

-- For one edge and one cover vertex there are one long path, on 48 vertices, and one dumbbell, on
-- the next 6 vertices, whose end triangles are closed by the last two edges.
example : tokens 1 2 1 =
    (List.range 47).map (fun y => (y, y + 1)) ++
      [(48, 49), (49, 50), (50, 51), (51, 52), (52, 53), (48, 50), (51, 53)] := by decide

-- One vertex covers an edge, none does not.
example : PointSetEmbeddabilityFeasible (target [(0, 1)] 1) :=
  target_feasible_iff.mpr ⟨{0}, by decide, by decide⟩

example : ¬PointSetEmbeddabilityFeasible (target [(0, 1)] 0) := by
  rw [target_feasible_iff]
  rintro ⟨V, hV, h⟩
  obtain rfl := Finset.card_eq_zero.mp (Nat.le_zero.mp hV)
  simpa using h (0, 1) (by simp)

-- A single polynomial-time map distinguishes the empty conjunction, the empty clause and an
-- undecodable SAT input.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    pointSetEmbeddabilityDec (f (encodeCNF [])) = true ∧
    pointSetEmbeddabilityDec (f (encodeCNF [[]])) = false ∧
    pointSetEmbeddabilityDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_pointSetEmbeddability
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.PointSetEmbeddabilityHardness
