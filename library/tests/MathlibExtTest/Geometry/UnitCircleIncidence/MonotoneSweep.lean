/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.UnitCircleIncidence.MonotoneSweep

namespace MathlibExt.Geometry.UnitCircleIncidence

open Set Function MathlibExt.Geometry.SzemerediTrotter MonotoneSweep

/-- The diagonal arc from `(0, 0)` to `(1, 1)`, the graph of the identity over `[0, 1]`. -/
noncomputable def diagonal : MonotoneArc where
  start := (0, 0)
  finish := (1, 1)
  forward := zero_lt_one
  height := id
  continuous_height := continuous_id
  height_start := rfl
  height_finish := rfl

/-- The midpoint `(1 / 2, 1 / 2)` lies on the diagonal arc. -/
example : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ diagonal.curve :=
  diagonal.mk_mem_curve (x := 1 / 2) ⟨by norm_num [diagonal], by norm_num [diagonal]⟩

/-- The point `(2, 2)` lies on the line `y = x` but not on the diagonal arc. -/
example : ((2 : ℝ), (2 : ℝ)) ∉ diagonal.curve := by
  rintro ⟨x, hx, hxy⟩
  have h : x = 2 := congrArg Prod.fst hxy
  have hx1 : x ≤ 1 := hx.2
  linarith

/-- The sweep bound for drawings by `x`-monotone arcs. -/
example (D : MonotoneDrawing) : D.edges.card ≤ 3 * D.vertices.card :=
  D.card_edges_le_three_mul

/-- The planar edge bound for a crossing-free set of edges in a drawing by graphs of continuous
functions, applied with `t` the set of all vertices. -/
example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : GraphDrawing G) (hx : Injective fun v => (D.vertexMap v).1)
    (hmono : ∀ u v : V, ∀ h : G.Adj u v, (D.vertexMap u).1 < (D.vertexMap v).1 →
      ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc (D.vertexMap u).1 (D.vertexMap v).1) ∧
        range (D.edgeArc h).toFun =
          (fun x => (x, φ x)) '' Icc (D.vertexMap u).1 (D.vertexMap v).1)
    (E : Finset (Sym2 V)) (hsub : E ⊆ G.edgeFinset)
    (hfree : ∀ x ∈ D.crossings,
      CrossingDeletion.firstEdge x ∉ E ∨ CrossingDeletion.secondEdge x ∉ E) :
    E.card ≤ 3 * Fintype.card V := by
  rw [← Finset.card_univ]
  exact monotone_edge_bound D hx hmono Finset.univ E hsub
    (fun _ _ => Finset.subset_univ _) hfree

end MathlibExt.Geometry.UnitCircleIncidence
