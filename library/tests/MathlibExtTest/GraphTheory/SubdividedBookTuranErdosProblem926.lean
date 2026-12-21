/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.SubdividedBookTuranErdosProblem926

/-! # Boundary checks for the subdivided book bound -/

namespace MathlibExtTest.GraphTheory.SubdividedBookTuran

open SimpleGraph MathlibExt.GraphTheory.SubdividedBookTuranErdosProblem926Wanted

private abbrev Index := {p : Fin 4 × Fin 4 // p.1 < p.2}
private abbrev Vertex := Unit ⊕ Fin 4 ⊕ Index
private abbrev centre : Vertex := .inl ()
private abbrev branch (i : Fin 4) : Vertex := .inr (.inl i)
private abbrev side (p : Index) : Vertex := .inr (.inr p)

-- At the smallest required k, all six subdivision vertices are distinct from the five
-- other vertices. In particular, no ten-vertex host can contain this graph as a subgraph.
example : Fintype.card Vertex = 11 := by decide

example (G : SimpleGraph (Fin 10)) : (hGraph 4).Free G := by
  rintro ⟨f⟩
  have h := Fintype.card_le_of_injective _ f.injective
  have hc : Fintype.card Vertex = 11 := by decide
  change Fintype.card Vertex ≤ Fintype.card (Fin 10) at h
  simp only [hc, Fintype.card_fin] at h
  omega

-- Test adjacency in both directions rather than just counting vertices.
example (i : Fin 4) (p : Index) : (hGraph 4).Adj (side p) (branch i) ↔
    i = p.val.1 ∨ i = p.val.2 := by simp [hGraph, side, branch, fromRel_adj]

example (i : Fin 4) (p : Index) : (hGraph 4).Adj centre (branch i) ∧
    ¬ (hGraph 4).Adj centre (side p) := by simp [hGraph, centre, side, branch, fromRel_adj]

-- Extra host edges are allowed; this is ordinary, not induced, containment.
example : (hGraph 4).IsContained (⊤ : SimpleGraph Vertex) := IsContained.of_le le_top

-- The public bound includes the empty host, with no positive-order hypothesis.
example : extremalNumber 0 (hGraph 4) = 0 := by
  obtain ⟨C, hC⟩ := extremalNumberThreeHalves_holds 4 (by decide)
  have h := hC 0
  simpa [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using h

/--
info: 'MathlibExt.GraphTheory.SubdividedBookTuranErdosProblem926Wanted.extremalNumberThreeHalves_holds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms extremalNumberThreeHalves_holds

end MathlibExtTest.GraphTheory.SubdividedBookTuran
