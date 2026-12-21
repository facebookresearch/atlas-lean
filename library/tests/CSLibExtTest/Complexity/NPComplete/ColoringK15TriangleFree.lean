/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ColoringK15TriangleFree

/-! # Restricted GRAPH K-COLORABILITY: membership and boundary cases -/

namespace MetaMathlibExt.Complexity.NPComplete.ColoringK15TriangleFree

open MetaMathlibExt.BitstringEncoding
open GraphColoring (GraphColoringInstance)

example : coloringK15TriangleFreeDec ∈ Cslib.Complexity.NP := coloringK15TriangleFree_mem_NP

-- An undecodable instance is rejected.
example : coloringK15TriangleFreeDec [] = false := by
  have hd : bitDecode (α := GraphColoringInstance) [] = none := rfl
  simp [coloringK15TriangleFreeDec, hd]

-- The empty graph admits a coloring even with zero colors, but the bound must be positive.
example : coloringK15TriangleFreeDec (bitEncode ((0, [], 0) : GraphColoringInstance)) = false := by
  simp [coloringK15TriangleFreeDec, bitDecode_bitEncode, WellFormed]

-- One color suffices for a single isolated vertex.
example : coloringK15TriangleFreeDec (bitEncode ((1, [], 1) : GraphColoringInstance)) = true := by
  let i : GraphColoringInstance := (1, [], 1)
  have hw : WellFormed i := by
    refine ⟨by simp [GraphColoring.WellFormed, i], by decide,
      SimpleGraph.cliqueFree_of_card_lt (by simp [i]), ?_⟩
    rintro ⟨f⟩
    have h := Fintype.card_le_of_injective f f.injective
    simp [i] at h
  have hf : GraphColoring.GraphColoringFeasible i :=
    (GraphColoring.Graph i).colorable_of_fintype.mono (by simp [i])
  change coloringK15TriangleFreeDec (bitEncode i) = true
  simp [coloringK15TriangleFreeDec, bitDecode_bitEncode, hw, hf]

-- A triangle is excluded even when there are enough colors for all three vertices.
example : ¬ WellFormed (3, [(1, 0), (0, 2), (2, 1)], 3) := by
  intro hw
  apply hw.2.2.1 Finset.univ
  refine ⟨?_, by simp⟩
  intro u _ v _ h
  simp only [GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> first | exact (h rfl).elim | decide

-- A five-leaf star with its center last and mixed edge orientations is also excluded.
example : ¬ WellFormed (6, [(0, 5), (5, 1), (2, 5), (5, 3), (4, 5)], 2) := by
  intro hw
  apply hw.2.2.2
  let f : Fin 1 ⊕ Fin 5 → Fin 6 := Sum.elim (fun _ => 5) Fin.castSucc
  have hf : Function.Injective f := by
    intro u v
    cases u <;> cases v <;> simp [f, Fin.ext_iff] <;> omega
  refine ⟨⟨⟨f, hf⟩, ?_⟩⟩
  intro u v
  change (GraphColoring.Graph (6, [(0, 5), (5, 1), (2, 5), (5, 3), (4, 5)], 2)).Adj
    (f u) (f v) ↔ (completeBipartiteGraph (Fin 1) (Fin 5)).Adj u v
  simp only [GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    completeBipartiteGraph_adj, f]
  rcases u with a | a <;> rcases v with b | b <;> fin_cases a <;> fin_cases b <;> decide

#print axioms coloringK15TriangleFree_mem_NP

end MetaMathlibExt.Complexity.NPComplete.ColoringK15TriangleFree
