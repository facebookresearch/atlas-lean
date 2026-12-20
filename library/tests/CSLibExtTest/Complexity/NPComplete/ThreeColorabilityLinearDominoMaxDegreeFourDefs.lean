/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityLinearDominoMaxDegreeFourDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLinearDominoMaxDegreeFour

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)

/-- The claw `K_{1,3}`: center `0` and leaves `1, 2, 3`. -/
private abbrev claw : GraphColoringInstance := (4, [(0, 1), (0, 2), (0, 3)], 3)

/-- The diamond: `K_4` on `0, 1, 2, 3` without the edge `{0, 1}`. -/
private abbrev diamond : GraphColoringInstance := (4, [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 3)

/-- The complete graph `K_6`, in which every vertex has five neighbors. -/
private abbrev k6 : GraphColoringInstance :=
  (6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
    (2, 5), (3, 4), (3, 5), (4, 5)], 3)

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : GraphColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], 3)

private theorem claw_graph : Graph claw = SimpleGraph.starGraph 0 := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.starGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

private theorem diamond_graph :
    Graph diamond = (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)} := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff]
  fin_cases u <;> fin_cases v <;> decide

private theorem k6_graph : Graph k6 = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- An embedding of a graph on `Fin 4` into a graph on `Fin 3` cannot be injective. -/
private theorem not_indContained_of_three (H : SimpleGraph (Fin 4)) (G : SimpleGraph (Fin 3)) :
    ¬ H.IsIndContained G := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this

/-- The claw is an induced claw of itself, so the claw clause rejects it. -/
example : ¬ WellFormed claw := fun h => h.2.2.1 (by rw [claw_graph])

/-- The diamond is an induced diamond of itself, so the diamond clause rejects it. -/
example : ¬ WellFormed diamond := fun h => h.2.2.2.1 (by rw [diamond_graph])

/-- Every vertex of `K_6` has five neighbors, so the degree bound rejects it. -/
example : ¬ WellFormed k6 := by
  rintro ⟨-, -, -, -, h⟩
  have h0 := h 0
  rw [k6_graph, SimpleGraph.neighborSet_top, Set.ncard_compl, Set.ncard_singleton] at h0
  simp at h0

/-- The triangle is claw-free, diamond-free and of maximum degree `2`, and it is 3-colorable. -/
example : threeColorabilityLinearDominoMaxDegreeFourDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle := by
    refine ⟨by unfold GraphColoring.WellFormed; decide, rfl, not_indContained_of_three _ _,
      not_indContained_of_three _ _, fun v => ?_⟩
    calc ((Graph triangle).neighborSet v).ncard ≤ Nat.card (Fin 3) := Set.ncard_le_card _
      _ ≤ 4 := by simp
  have hf : GraphColoringFeasible triangle := (Graph triangle).colorable_of_fintype.mono (by simp)
  simp [threeColorabilityLinearDominoMaxDegreeFourDec, bitDecode_bitEncode, hw, hf]

/-- The number of colors must be `3`. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 4) : GraphColoringInstance) := fun h =>
  absurd h.2.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : threeColorabilityLinearDominoMaxDegreeFourDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [threeColorabilityLinearDominoMaxDegreeFourDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLinearDominoMaxDegreeFour
