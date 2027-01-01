/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Oriented boundary integral of a closed polygonal set

A closed polygonal set is a closed bounded subset `X` of the plane that is the closure of its
interior and whose boundary is a finite union of segments. Its boundary is subdivided into
nondegenerate edges meeting only at shared endpoints, each directed with the interior on its left,
and the oriented boundary integral of a continuous function `f` is the sum over the directed edges
`a → b` of `∫₀¹ f (a + t (b - a)) (b - a) dt`.

## Main definitions

* `MathlibExt.Analysis.Complex.IsOrientedBoundaryIntegral X f I`: `I` is an oriented boundary
  integral of `f` over the boundary of the closed polygonal set `X`.
* `MathlibExt.Analysis.Complex.IsClosedPolygonalSet`,
  `MathlibExt.Analysis.Complex.IsDirectedEdgeSubdivision`,
  `MathlibExt.Analysis.Complex.directedEdgeSum`: the closed polygonal set, the subdivision of its
  boundary into directed edges, and the sum of the edge integrals.

## Implementation notes

The plane is `ℂ` and the boundary of `X` is `frontier X`. An edge from `a` to `b` is the pair
`(a, b)`, its points are those of `segment ℝ a b`, and a finite family of edges is a `Finset` of
pairs. The edges meet only at shared endpoints: two distinct edges have no common point other than
an endpoint of both, which in particular excludes an edge together with its reverse. The interior
is on the left of the edge from `a` to `b` when some `ε > 0` has
`0 < ((z - a) / (b - a)).im` for every interior point `z` of `X` at distance less than `ε` from
the midpoint of the edge. The function `f` is given on all of `ℂ`; only its values on the boundary
enter, and it is continuous on the boundary. The predicate holds for the sum over any one directed
subdivision; that the sum does not depend on the subdivision is not asserted.

## References

* [D. R. Wilkins, *Course 214: Functions of a Complex Variable*
  (§4.2, printed p. 46; §4.1, p. 45) (not read; unverified)][wilkins2008course214s4]
-/

@[expose] public section

open Set

namespace MathlibExt.Analysis.Complex

-- A closed polygonal set: closed, bounded, equal to the closure of its interior, and with boundary
-- a finite union of segments.
@[nolint docBlame]
def IsClosedPolygonalSet (X : Set ℂ) : Prop :=
  IsClosed X ∧ Bornology.IsBounded X ∧ X = closure (interior X) ∧
    ∃ S : Finset (ℂ × ℂ), frontier X = ⋃ s ∈ S, segment ℝ s.1 s.2

-- A subdivision of the boundary of `X` into nondegenerate edges `(a, b)`, directed from `a` to
-- `b`, that meet only at shared endpoints and have the interior of `X` on their left near their
-- midpoints.
@[nolint docBlame]
def IsDirectedEdgeSubdivision (X : Set ℂ) (E : Finset (ℂ × ℂ)) : Prop :=
  (∀ e ∈ E, e.1 ≠ e.2) ∧ frontier X = ⋃ e ∈ E, segment ℝ e.1 e.2 ∧
    (∀ e ∈ E, ∀ e' ∈ E, e ≠ e' →
      segment ℝ e.1 e.2 ∩ segment ℝ e'.1 e'.2 ⊆ ({e.1, e.2} : Set ℂ) ∩ {e'.1, e'.2}) ∧
    ∀ e ∈ E, ∃ ε > 0, ∀ z ∈ interior X, dist z (midpoint ℝ e.1 e.2) < ε →
      0 < ((z - e.1) / (e.2 - e.1)).im

-- The sum over the directed edges `(a, b)` of `E` of `∫₀¹ f (a + t (b - a)) (b - a) dt`.
@[nolint docBlame]
noncomputable def directedEdgeSum (E : Finset (ℂ × ℂ)) (f : ℂ → ℂ) : ℂ :=
  ∑ e ∈ E, ∫ t in (0 : ℝ)..1, f (e.1 + t * (e.2 - e.1)) * (e.2 - e.1)

/-- **Oriented boundary integral of a polygonal set.** A closed polygonal set is a closed bounded
set $X \subset \mathbb C$ such that $X = \overline{\operatorname{int} X}$ and $\partial X$ is a
finite union of straight segments. Subdivide its boundary into nondegenerate edges meeting only at
shared endpoints. Direct each edge from $a$ to $b$ with the interior locally on its left: for
interior points $z$ sufficiently close to the midpoint, $\operatorname{Im}((z - a)/(b - a)) > 0$.
For a continuous function $f : \partial X \to \mathbb C$, its oriented boundary integral is the sum
of the integrals on these directed edges:

$$\int_{\partial X} f(z) \, dz = \sum_{a \to b} \int_0^1 f\bigl(a + t(b - a)\bigr)(b - a) \, dt.$$

Here $I$ is an oriented boundary integral of $f$ over $\partial X$: $X$ is a closed polygonal set,
$f$ is continuous on $\partial X$, and $I$ is this sum for some subdivision of $\partial X$ into
directed edges as above. The definition does not assert that the sum is the same for every such
subdivision.

Source: [D. R. Wilkins, *Course 214: Functions of a Complex Variable*
(§4.2, printed p. 46; §4.1, p. 45) (not read; unverified)][wilkins2008course214s4]. -/
def IsOrientedBoundaryIntegral (X : Set ℂ) (f : ℂ → ℂ) (I : ℂ) : Prop :=
  IsClosedPolygonalSet X ∧ ContinuousOn f (frontier X) ∧
    ∃ E : Finset (ℂ × ℂ), IsDirectedEdgeSubdivision X E ∧ I = directedEdgeSum E f

end MathlibExt.Analysis.Complex
