/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityGirthNineDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityGirthNine

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)

/-- The triangle on `0, 1, 2` with three colors. -/
private abbrev triangle : GraphColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], 3)

/-- One vertex and no edges, with three colors. -/
private abbrev point : GraphColoringInstance := (1, [], 3)

private theorem triangle_graph : Graph triangle = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

private theorem point_graph : Graph point = ⊥ := by
  ext u v
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The triangle is a simple edge list with `K = 3` and is 3-colorable. -/
example : GraphColoring.WellFormed triangle ∧ GraphColoringFeasible triangle := by
  refine ⟨by unfold GraphColoring.WellFormed; decide, ?_⟩
  show (Graph triangle).Colorable 3
  rw [triangle_graph]
  exact SimpleGraph.Coloring.colorable (SimpleGraph.Coloring.mk id fun h => h)

/-- The triangle has girth `3`, so the girth condition, and only it, rejects it. -/
example : ¬ WellFormed triangle := by
  rintro ⟨-, -, h⟩
  rw [triangle_graph, SimpleGraph.egirth_top (by simp)] at h
  exact absurd h (by decide)

/-- The decision problem rejects the triangle although it is 3-colorable. -/
example : threeColorabilityGirthNineDec (bitEncode triangle) = false := by
  have h : ¬ WellFormed triangle := by
    rintro ⟨-, -, h⟩
    rw [triangle_graph, SimpleGraph.egirth_top (by simp)] at h
    exact absurd h (by decide)
  simp [threeColorabilityGirthNineDec, bitDecode_bitEncode, h]

/-- An acyclic graph has infinite girth: the one-vertex graph is accepted. -/
example : threeColorabilityGirthNineDec (bitEncode point) = true := by
  have hw : WellFormed point :=
    ⟨by unfold GraphColoring.WellFormed; decide, rfl, by simp [point_graph]⟩
  have hf : GraphColoringFeasible point := by
    show (Graph point).Colorable 3
    rw [point_graph]
    exact ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun h => by simp at h⟩
  simp [threeColorabilityGirthNineDec, bitDecode_bitEncode, hw, hf]

/-- The number of colors must be `3`: the same graph with four colors is malformed. -/
example : ¬ WellFormed ((1, [], 4) : GraphColoringInstance) := fun h => absurd h.2.1 (by decide)

/-- A self-loop is malformed, as in GRAPH COLORING. -/
example : ¬ WellFormed ((1, [(0, 0)], 3) : GraphColoringInstance) := by
  rintro ⟨h, -⟩
  revert h
  unfold GraphColoring.WellFormed
  decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : threeColorabilityGirthNineDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [threeColorabilityGirthNineDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityGirthNine
