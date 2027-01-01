/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityC4FreeMemNP

/-! # 3-COLORABILITY OF C4-FREE GRAPHS: membership and boundary cases -/

namespace CSLibExtTest.Complexity.NPComplete.ThreeColorabilityC4FreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC4Free
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

example : threeColorabilityC4FreeDec ∈ Cslib.Complexity.NP := threeColorabilityC4Free_mem_NP

-- An undecodable bit string is rejected.
example : threeColorabilityC4FreeDec [] = false := by
  have hd : bitDecode (α := GraphColoringInstance) [] = none := rfl
  simp [threeColorabilityC4FreeDec, hd]

-- A triangle, with mixed edge orientations and three colors.
private abbrev triangle : GraphColoringInstance := (3, [(1, 0), (1, 2), (2, 0)], 3)

-- Three vertices are too few for an induced `C_4`, and three colors suffice.
example : threeColorabilityC4FreeDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle := by
    refine ⟨⟨by unfold GraphColoring.WellFormed; decide, by decide, fun ⟨f⟩ => ?_⟩, rfl⟩
    have h := Fintype.card_le_of_injective f f.injective
    simp at h
  have hf : GraphColoring.GraphColoringFeasible triangle :=
    (Graph triangle).colorable_of_fintype.mono (by simp)
  simp [threeColorabilityC4FreeDec, bitDecode_bitEncode, hw, hf]

-- With four colors the triangle is not an instance of 3-COLORABILITY.
example : threeColorabilityC4FreeDec
    (bitEncode ((3, [(1, 0), (1, 2), (2, 0)], 4) : GraphColoringInstance)) = false := by
  simp only [threeColorabilityC4FreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, h⟩, -⟩
  exact absurd h (by decide)

-- The cycle `0 - 1 - 2 - 3 - 0`, with mixed edge orientations, is excluded although two colors
-- suffice for it.
example : threeColorabilityC4FreeDec
    (bitEncode ((4, [(0, 1), (2, 1), (2, 3), (0, 3)], 3) : GraphColoringInstance)) = false := by
  simp only [threeColorabilityC4FreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨⟨-, -, h⟩, -⟩, -⟩
  refine h ⟨⟨Function.Embedding.refl _, fun {u v} => ?_⟩⟩
  change (Graph ((4, [(0, 1), (2, 1), (2, 3), (0, 3)], 3) : GraphColoringInstance)).Adj u v ↔
    (SimpleGraph.cycleGraph 4).Adj u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> decide

end CSLibExtTest.Complexity.NPComplete.ThreeColorabilityC4FreeMemNP
