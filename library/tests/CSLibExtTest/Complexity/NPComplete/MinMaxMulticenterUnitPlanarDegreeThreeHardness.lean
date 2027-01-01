/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinMaxMulticenterUnitPlanarDegreeThreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to MIN-MAX MULTICENTER with unit weights and lengths on planar graphs of
maximum degree 3

The map keeps the vertices of a DOMINATING SET instance that have neighbours, relabels them, adds
isolated vertices, and gives unit weights and lengths.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinMaxMulticenterUnitPlanarDegreeThreeHardness

open MetaMathlibExt.Complexity.NPComplete MinMaxMulticenterUnitPlanarDegreeThree
open Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary Cslib.CookLevin

-- One edge gives three vertices: its endpoints `4` and `7` become `0` and `1`, and `2` is isolated.
-- With seven vertices fewer, the bound `9` becomes `2`.
example : unit (compress (10, [(7, 4)], 9)) = (3, [(1, 0, 1)], [1, 1, 1], 2, 1, 1) := by decide

-- The number of vertices may be exponential in the length of the instance.
example : compress (2 ^ 100, [(0, 2 ^ 99)], 2 ^ 100 - 1) = (3, [(0, 1)], 2) := by decide

-- A path on three vertices: the label of an endpoint counts the smaller endpoints with repetitions.
example : compress (3, [(0, 1), (1, 2)], 1) = (5, [(0, 1), (1, 3)], 3) := by decide

-- The two isolated vertices need more than the bound `1`, and the new bound is `0`.
example : (compress (5, [(0, 1)], 1)).2.2 = 0 := by decide

-- The bound `0` stays `0`.
example : (compress (2, [(0, 1)], 0)).2.2 = 0 := by decide

-- An endpoint that is not a vertex gets a label that is not a vertex.
example : compress (2, [(0, 7)], 1) = (3, [(0, 3)], 2) := by decide

-- The formula `x₀` is mapped to a yes-instance, and the formula `x₀ ∧ ¬x₀` and the empty bit
-- string, which encodes no formula, are mapped to no-instances.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    minMaxMulticenterUnitPlanarDegreeThreeDec (f (encodeCNF [[(0, true)]])) = true ∧
    minMaxMulticenterUnitPlanarDegreeThreeDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    minMaxMulticenterUnitPlanarDegreeThreeDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minMaxMulticenterUnitPlanarDegreeThree
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  exact ⟨⟨fun _ => true, by simp⟩, by simp [CNFSat], satDec_of_decodeCNF_eq_none rfl⟩

example : NPHard minMaxMulticenterUnitPlanarDegreeThreeDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_minMaxMulticenterUnitPlanarDegreeThree

end CSLibExtTest.Complexity.NPComplete.MinMaxMulticenterUnitPlanarDegreeThreeHardness
