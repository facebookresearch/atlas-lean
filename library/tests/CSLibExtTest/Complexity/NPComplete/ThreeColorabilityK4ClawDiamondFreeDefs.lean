/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)

/-- The claw `K_{1,3}`: center `0` and leaves `1, 2, 3`. -/
private abbrev claw : GraphColoringInstance := (4, [(0, 1), (0, 2), (0, 3)], 3)

/-- The diamond: `K_4` on `0, 1, 2, 3` without the edge `{0, 1}`. -/
private abbrev diamond : GraphColoringInstance := (4, [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 3)

/-- The complete graph `K_4`. -/
private abbrev k4 : GraphColoringInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 3)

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

private theorem k4_graph : Graph k4 = ⊤ := by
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
example : ¬ WellFormed claw := fun h => h.2.2.2.1 (by rw [claw_graph])

/-- The diamond is an induced diamond of itself, so the diamond clause rejects it. -/
example : ¬ WellFormed diamond := fun h => h.2.2.2.2 (by rw [diamond_graph])

/-- `K_4` has a 4-clique, so the `K_4` clause rejects it. -/
example : ¬ WellFormed k4 := by
  rintro ⟨-, -, h, -⟩
  rw [k4_graph] at h
  exact h Finset.univ ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩

/-- The claw is bipartite, hence 3-colorable, yet the decision problem rejects it. -/
example : GraphColoringFeasible claw ∧
    threeColorabilityK4ClawDiamondFreeDec (bitEncode claw) = false := by
  have hc : (Graph claw).Colorable 2 :=
    ⟨SimpleGraph.Coloring.mk (fun v => if v = 0 then 0 else 1) fun {u v} h => by
      rw [claw_graph, SimpleGraph.starGraph_adj] at h
      rcases h with ⟨hne, rfl | rfl⟩ <;> simp_all [eq_comm]⟩
  have hw : ¬ WellFormed claw := fun h => h.2.2.2.1 (by rw [claw_graph])
  exact ⟨hc.mono (by decide), by simp [threeColorabilityK4ClawDiamondFreeDec,
    bitDecode_bitEncode, hw]⟩

/-- The triangle has fewer than four vertices, so it excludes all three graphs, and it is
3-colorable: the decision problem accepts it. -/
example : threeColorabilityK4ClawDiamondFreeDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle :=
    ⟨by unfold GraphColoring.WellFormed; decide, rfl,
      SimpleGraph.cliqueFree_of_card_lt (by simp), not_indContained_of_three _ _,
      not_indContained_of_three _ _⟩
  have hf : GraphColoringFeasible triangle := (Graph triangle).colorable_of_fintype.mono (by simp)
  simp [threeColorabilityK4ClawDiamondFreeDec, bitDecode_bitEncode, hw, hf]

/-- The number of colors must be `3`. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 4) : GraphColoringInstance) := fun h =>
  absurd h.2.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : threeColorabilityK4ClawDiamondFreeDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [threeColorabilityK4ClawDiamondFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree
