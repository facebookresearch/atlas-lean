/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Polytope.Faces
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Facets and vertex graphs of polytope products

The polytopes are convex hulls of finite sets, using the exposed-face,
face-number and ordinary vertex-graph model. Both factors have positive affine
dimension; no full-dimensional embedding or simplicity assumption is imposed.

The statements are affine and combinatorial, so the norm on the product of the
ambient real spaces does not affect them.

## References

* [S. Korotov and J. E. Vatne, *On dihedral angle sums and number of facets for
  product polytopes* (Theorem 1, equations (2) and (4), pp. 4–5)][korotovVatne2024products].
* [J. Pfeifle, V. Pilaud and F. Santos, *Polytopality and Cartesian products of
  graphs* (opening of §2, p. 7 of the authors' copy)][pfeiflePilaudSantos2012products].
-/

@[expose] public section

namespace WantedExt.Geometry.PolytopeProducts

open Set MathlibExt.Geometry.Polytope

/-- A facet of the polytope `conv s` is a nonempty exposed face of affine
codimension one. The nonempty condition distinguishes vertices of a segment
from the empty face, whose natural-number dimension is also zero. -/
def IsFacet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset E) (F : Set E) : Prop :=
  F ∈ faces s ∧ F.Nonempty ∧
    Module.finrank ℝ (affineSpan ℝ F).direction + 1 = dim s

/-- **Facets of a product of polytopes.** For positive-dimensional convex polytopes
`P = conv s` and `Q = conv t`, the facets of `P × Q` are exactly `F × Q`, for facets
`F` of `P`, and `P × G`, for facets `G` of `Q`. The finite generating sets may include
nonvertices; all faces and dimensions concern their convex hulls.

Source: [S. Korotov and J. E. Vatne, *On dihedral angle sums and number of facets for
product polytopes* (Theorem 1, equation (4), p. 5)][korotovVatne2024products]. -/
theorem_wanted facets_product {n m : ℕ}
    (s : Finset (EuclideanSpace ℝ (Fin n)))
    (t : Finset (EuclideanSpace ℝ (Fin m)))
    (hs : 0 < dim s) (ht : 0 < dim t) :
    ∀ F : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      IsFacet (s ×ˢ t) F ↔
        (∃ A : Set (EuclideanSpace ℝ (Fin n)),
          IsFacet s A ∧ F = A ×ˢ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin m)))) ∨
        (∃ B : Set (EuclideanSpace ℝ (Fin m)),
          IsFacet t B ∧ F = convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n))) ×ˢ B)

/-- **Number of facets of a product of polytopes.** For positive-dimensional convex
polytopes `P = conv s` and `Q = conv t`, `f(P × Q) = f(P) + f(Q)`. Each facet count
uses `faceNumber` at one less than the polytope's actual affine dimension, not the
ambient dimension.

Source: [S. Korotov and J. E. Vatne, *On dihedral angle sums and number of facets for
product polytopes* (Theorem 1, equation (2), p. 4)][korotovVatne2024products]. -/
theorem_wanted facet_count_product {n m : ℕ}
    (s : Finset (EuclideanSpace ℝ (Fin n)))
    (t : Finset (EuclideanSpace ℝ (Fin m)))
    (hs : 0 < dim s) (ht : 0 < dim t) :
    faceNumber (s ×ˢ t) (dim (s ×ˢ t) - 1) =
      faceNumber s (dim s - 1) + faceNumber t (dim t - 1)

/-- **Ordinary vertex graph of a product of polytopes.** For positive-dimensional
convex polytopes `P = conv s` and `Q = conv t`, a coordinate-preserving graph isomorphism
identifies the ordinary vertex graph of `P × Q` with the box (Cartesian) product of
the factor graphs. Adjacent pairs agree in one coordinate and are adjacent in the other.
This is not the tensor or strong graph product.

The graph correspondence also holds for point factors, so the positive-dimension
conditions are not needed for the graph isomorphism itself.

Source: [J. Pfeifle, V. Pilaud and F. Santos, *Polytopality and Cartesian products of
graphs* (opening of §2, p. 7 of the authors' copy)][pfeiflePilaudSantos2012products]. -/
theorem_wanted vertex_graph_product {n m : ℕ}
    (s : Finset (EuclideanSpace ℝ (Fin n)))
    (t : Finset (EuclideanSpace ℝ (Fin m)))
    (_hs : 0 < dim s) (_ht : 0 < dim t) :
    ∃ e : graph (s ×ˢ t) ≃g graph s □ graph t,
      ∀ v, ((e v).1 : EuclideanSpace ℝ (Fin n)) = v.val.1 ∧
        ((e v).2 : EuclideanSpace ℝ (Fin m)) = v.val.2

end WantedExt.Geometry.PolytopeProducts
