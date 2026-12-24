/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # Smooth drawings of simple graphs in the real plane -/

@[expose] public section

open Set
open scoped ContDiff

namespace MathlibExt.Geometry

/-- **Smooth plane drawing of a simple graph.** Vertices are represented by distinct
points of the real plane. Each edge is represented by a smooth, injective, regular
parametrization on $[0, 1]$, with the two endpoint parameters giving the vertices of
the edge in either order. No interior parameter maps to any vertex. Regularity means
the derivative within $[0, 1]$ is nonzero, including at the endpoints.

Sources: The Open Problems Project, Problem 30, "Thrackles", https://topp.openproblem.net/p30,
for drawing edges as smooth arcs; R. Fulek and J. Pach, *Thrackles: An Improved Upper
Bound*, GD 2017, §1, p. 160, https://doi.org/10.1007/978-3-319-73915-1_14, for the
vertex-avoidance rule. Regular parametrizations specify the tangent convention here. -/
structure SmoothPlaneDrawing {V : Type*} (G : SimpleGraph V) where
  /-- The location of each vertex. -/
  vertex : V → ℝ × ℝ
  /-- Distinct vertices have distinct locations. -/
  vertex_injective : Function.Injective vertex
  /-- The parametrization of each edge, used only on `[0, 1]`. -/
  curve : G.edgeSet → ℝ → ℝ × ℝ
  /-- The edge parametrization is smooth on its parameter interval. -/
  curve_smooth : ∀ e, ContDiffOn ℝ ∞ (curve e) (Icc 0 1)
  /-- The edge has no vanishing velocity within its parameter interval. -/
  curve_regular : ∀ e t, t ∈ Icc (0 : ℝ) 1 → derivWithin (curve e) (Icc 0 1) t ≠ 0
  /-- The edge is simple: no two parameters in `[0, 1]` give the same point. -/
  curve_injOn : ∀ e, InjOn (curve e) (Icc 0 1)
  /-- The parametrization chooses one of the two orders of the edge endpoints. -/
  curve_endpoints : ∀ e, ∃ u v : V,
    Sym2.mk u v = e.val ∧ curve e 0 = vertex u ∧ curve e 1 = vertex v
  /-- No edge contains any vertex at an interior parameter. -/
  curve_avoids_vertices : ∀ e t, t ∈ Ioo (0 : ℝ) 1 → ∀ v, curve e t ≠ vertex v

namespace SmoothPlaneDrawing

variable {V : Type*} {G : SimpleGraph V} (D : SmoothPlaneDrawing G)

/-- **Trace of a drawn edge.** The image of the full closed parameter interval of the edge,
including its two endpoints.

Source: derived here from the edge parametrization in the smooth-arc convention of The
Open Problems Project, Problem 30, "Thrackles", https://topp.openproblem.net/p30. -/
def trace (e : G.edgeSet) : Set (ℝ × ℝ) := D.curve e '' Icc 0 1

/-- **Tangent direction of a drawn edge.** The real linear subspace spanned by the derivative
of the edge within $[0, 1]$ at $t$. For $t \in [0, 1]$ it is the direction of the tangent line;
regularity makes the derivative nonzero. At a common point, two tangent lines are distinct
exactly when their directions are distinct.

Source: The Open Problems Project, Problem 30, "Thrackles", https://topp.openproblem.net/p30, for
the comparison of tangent lines; taking the span is the parametrized encoding used here. -/
noncomputable def tangentDirection (e : G.edgeSet) (t : ℝ) : Submodule ℝ (ℝ × ℝ) :=
  Submodule.span ℝ {derivWithin (D.curve e) (Icc 0 1) t}

end SmoothPlaneDrawing
end MathlibExt.Geometry
