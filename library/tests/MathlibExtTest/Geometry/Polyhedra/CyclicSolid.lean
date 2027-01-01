/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Polyhedra.CyclicSolid
import MathlibExt.Analysis.Convex.TaxicabFaces
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

open CyclicSolid Set
open scoped goldenRatio

-- The products in the incidence tests are Euclidean inner products.
example (x y : V) : inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

-- At a concrete pole the last and first neighbors form a face with the pole,
-- whereas neighbors two steps apart cannot form an edge.
example : ∃ d : RingAt (pt 0 false false),
    exposed {pt 0 false false, d.a 4, d.a 0} ∧ ¬exposed {d.a 0, d.a 2} := by
  let x := pt 0 false false
  have hx : x ∈ verts := ⟨(0, false, false), rfl⟩
  obtain ⟨_, _, _, ⟨d, inj, _⟩, _, tri⟩ := model x hx
  have ne (i : Fin 5) : x ≠ d.a i := fun h =>
    (show (false, none) ≠ (false, some i) by simp) (inj h)
  have injA : Function.Injective d.a := by
    intro i j h
    have he : (false, some i) = (false, some j) := inj h
    simpa using he
  refine ⟨d, (tri _ (d.member 4) _ (d.member 0) (ne 4) (ne 0) (injA.ne (by decide))).mpr
    ⟨d.first 4, d.first 0, (d.law 4 0 (by decide)).1 (by decide)⟩, ?_⟩
  intro h
  obtain ⟨_, _, _, _, edge, _⟩ := model _ (d.member 0)
  have yes := (edge _ (d.member 2) (injA.ne (by decide))).mp h
  have no := (d.law 0 2 (by decide)).2.1 (by decide)
  linarith [Real.goldenRatio_pos]

-- An exposed vertex pair really cuts out a segment on the convex hull.
example {x y : V} (hx : x ∈ verts) (hy : y ∈ verts) (ne : x ≠ y) (h : x ⬝ᵥ y = φ) :
    IsExposed ℝ (convexHull ℝ verts) (segment ℝ x y) := by
  obtain ⟨_, _, _, _, edge, _⟩ := model x hx
  obtain ⟨L, hL⟩ := (edge y hy ne).mpr h (by simp)
  change ({x, y} : Set V) = L.toExposed verts at hL
  rw [← convexHull_pair, hL, ← TaxicabFaces.exposed_hull]
  exact ContinuousLinearMap.toExposed.isExposed
