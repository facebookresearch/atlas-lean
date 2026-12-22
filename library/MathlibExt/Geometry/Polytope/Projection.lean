/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The ambient space and convex-polytope model come from `LeanEval.Geometry.PlatonicClassification`
(leanprover/lean-eval, 38361be884302c7edce1908c4aef8296eb2cb27e, submitted by Kim Morrison).
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
These declarations have been relocated and kept in their existing namespace.
-/

module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Orthogonal views of convex polytopes

These definitions describe facets, edges, admissible viewing directions, and sides of an orthogonal
projection in three-dimensional Euclidean space.
-/

@[expose] public section

namespace MathlibExt.Geometry.PlatonicClassificationWanted.Geometry.PlatonicClassification

-- Keep the established public names of the polytope model.
set_option linter.dupNamespace false

/-- **Ambient Euclidean space of the Platonic classification.** For a natural number $n$, the real
Euclidean space $\mathbb{R}^n$: $n$-tuples of reals with the standard inner product and norm. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **Convex polytope.** A convex polytope in $\mathbb{R}^n$ is given by its vertex set: a finite
nonempty set $V \subseteq \mathbb{R}^n$ that equals the set of extreme points of its convex hull
$\operatorname{conv}(V)$. The polytope itself is the convex set $\operatorname{conv}(V)$. -/
structure ConvexPolytope (n : ℕ) where
  vertices : Finset (E n)
  vertices_nonempty : vertices.Nonempty
  vertices_eq_extremePoints :
    (vertices : Set (E n)) =
      Set.extremePoints ℝ (convexHull ℝ ((vertices : Set (E n))))

namespace ConvexPolytope

/-- **Underlying set of a convex polytope.** The underlying set of a convex polytope $P$ in
$\mathbb{R}^n$ is the convex hull of its vertex set. -/
def toSet {n : ℕ} (P : ConvexPolytope n) : Set (E n) :=
  convexHull ℝ ((P.vertices : Set (E n)))

/-- **Dimension of a convex polytope.** The dimension of a convex polytope
$P \subseteq \mathbb{R}^n$ is its affine dimension: the dimension of the real vector space
spanned by the differences $x - y$ of points $x, y \in P$. -/
noncomputable def dim {n : ℕ} (P : ConvexPolytope n) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ P.toSet)

/-- **Full-dimensional convex polytope.** A convex polytope $P \subseteq \mathbb{R}^n$ is
full-dimensional if its dimension equals $n$. -/
def IsFullDim {n : ℕ} (P : ConvexPolytope n) : Prop := P.dim = n

/-- **Face of a convex polytope.** A face of a convex polytope $P \subseteq \mathbb{R}^n$ is a
nonempty set of the form $\{x \in P : \ell(y) \le \ell(x) \text{ for all } y \in P\}$ for some
linear functional $\ell$ on $\mathbb{R}^n$, that is, the set of points where $\ell$ attains its
maximum over $P$. Taking $\ell = 0$ shows that $P$ itself is a face. -/
def IsFace {n : ℕ} (P : ConvexPolytope n) (F : Set (E n)) : Prop :=
  IsExposed ℝ P.toSet F ∧ F.Nonempty

/-- **Affine dimension of a set.** For a subset $F \subseteq \mathbb{R}^n$, its affine dimension is
the dimension of the real vector space spanned by the differences $x - y$ with $x, y \in F$.
The empty set and every single point get dimension $0$. -/
noncomputable def faceDim {n : ℕ} (F : Set (E n)) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ F)

end ConvexPolytope

end MathlibExt.Geometry.PlatonicClassificationWanted.Geometry.PlatonicClassification

namespace MathlibExt.Geometry.EquiprojectivePolyhedraWanted

open MathlibExt.Geometry.PlatonicClassificationWanted.Geometry.PlatonicClassification
open scoped InnerProductSpace

def IsFacet (P : ConvexPolytope 3) (F : Set (E 3)) : Prop :=
  P.IsFace F ∧ ConvexPolytope.faceDim F + 1 = P.dim

def IsAdmissible (P : ConvexPolytope 3) (u : E 3) : Prop :=
  ‖u‖ = 1 ∧ ∀ F : Set (E 3), IsFacet P F → u ∉ vectorSpan ℝ F

noncomputable def proj (u : E 3) (x : E 3) : E 3 := x - (⟪x, u⟫_ℝ / ‖u‖ ^ 2) • u

def sides (P : ConvexPolytope 3) (u : E 3) : Set (Set (E 3)) :=
  {F | IsExposed ℝ ((proj u) '' P.toSet) F ∧ F.Nonempty ∧ ConvexPolytope.faceDim F = 1}

end MathlibExt.Geometry.EquiprojectivePolyhedraWanted

namespace MathlibExt.Geometry.CompensatingEdgeFacePairsWanted

open MathlibExt.Geometry.PlatonicClassificationWanted.Geometry.PlatonicClassification
open scoped InnerProductSpace

def IsPolyEdge (P : ConvexPolytope 3) (e : Set (E 3)) : Prop :=
  P.IsFace e ∧ ConvexPolytope.faceDim e = 1

def IsOutwardNormal (P : ConvexPolytope 3) (f : Set (E 3)) (n : E 3) : Prop :=
  ‖n‖ = 1 ∧ (∀ w ∈ vectorSpan ℝ f, ⟪n, w⟫_ℝ = 0) ∧
    ∀ x ∈ P.toSet, ∀ y ∈ f, ⟪n, x - y⟫_ℝ ≤ 0

end MathlibExt.Geometry.CompensatingEdgeFacePairsWanted
