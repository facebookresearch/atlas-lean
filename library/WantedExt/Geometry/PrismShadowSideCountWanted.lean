/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Geometry.EquiprojectivePolyhedraWanted

/-!
# Side counts of prism shadows

The first assertion allows oblique prisms. The second specifies a family of right prisms
witnessing every side count from five onward.
-/

public section

namespace MathlibExt.Geometry.EquiprojectivePolyhedraWanted

open MathlibExt.Geometry.PlatonicClassificationWanted.Geometry.PlatonicClassification
open scoped InnerProductSpace

/-- Let `Q` be a two-dimensional convex polytope in Euclidean three-space with `n ≥ 3` edges,
counting whole one-dimensional exposed faces rather than subdivisions. For any vector `v`
outside the direction space of its affine plane, the convex hull of `Q` and its translate by
`v` is a full-dimensional `(n + 2)`-equiprojective polytope. Thus for every unit direction
not parallel to a facet plane, the orthogonal shadow has `n + 2` sides.

For each `k ≥ 5` there is a `k`-equiprojective prism of this form with a regular `(k - 2)`-gon
as base, embedded isometrically from the plane, and a nonzero translation perpendicular to it.

Source: [Hasan et al., *Some New Equiprojective Polyhedra* (arXiv:1009.2252v1, §1, p. 1,
first paragraph; §2, p. 2, prism definition and discussion after Theorem 1)][hasan2010some]
states the general count and explains equiprojectivity. [Hasan and Lubiw, *Equiprojective
Polyhedra* (CCCG 2003, §1, p. 47, third paragraph)][hasan2003equiprojective] gives the
regular-base case. The sources do not separately prove the right-prism existence statement
in this form. -/
public theorem_wanted prism_shadow_side_count :
    let edges := fun (d : ℕ) (Q : ConvexPolytope d) =>
      {e : Set (E d) | Q.IsFace e ∧ ConvexPolytope.faceDim e = 1}
    let prism := fun (B : Set (E 3)) (v : E 3) => convexHull ℝ (B ∪ (fun x => x + v) '' B)
    (∀ n : ℕ, 3 ≤ n → ∀ Q : ConvexPolytope 3, Q.dim = 2 → (edges 3 Q).encard = n →
      ∀ v : E 3, v ∉ vectorSpan ℝ Q.toSet →
        ∃ P : ConvexPolytope 3, P.toSet = prism Q.toSet v ∧ IsKEquiprojective P (n + 2)) ∧
    (∀ k : ℕ, 5 ≤ k →
      ∃ (R : ConvexPolytope 2) (f : E 2 →ᵃⁱ[ℝ] E 3) (v : E 3) (P : ConvexPolytope 3),
        R.IsRegular ∧ (edges 2 R).encard = ↑(k - 2) ∧ v ≠ 0 ∧
        (∀ w ∈ vectorSpan ℝ (f '' R.toSet), ⟪v, w⟫_ℝ = 0) ∧
        P.toSet = prism (f '' R.toSet) v ∧ IsKEquiprojective P k)

end MathlibExt.Geometry.EquiprojectivePolyhedraWanted
