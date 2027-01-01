/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib
public import WantedExt.Geometry.EquiprojectivePolyhedraWanted
public import MathlibExt.Geometry.Manifold.Riemannian.SphereGreatCircles

@[expose] public section

namespace MathlibExt.Geometry.FacetPlaneCrossingWanted

open MathlibExt.Geometry.PlatonicClassificationWanted.Geometry.PlatonicClassification
open MathlibExt.Geometry.EquiprojectivePolyhedraWanted
open MathlibExt.Geometry.SphereGreatCircles (greatCircleSet tangentSubspace)
open scoped InnerProductSpace

/-- **Local direction path.** For vectors $d$ and $m$ in $\mathbb{R}^3$, the local direction
path is the curve $\gamma(t) = (d + (t\,m))/(\sqrt{1 + t^{2}})$. For orthogonal unit vectors
it runs on the unit sphere, with $\gamma(0) = d$ and velocity $\gamma'(0) = m$. -/
noncomputable def directionPath (d m : E 3) : ℝ → E 3 :=
  fun t => (Real.sqrt (1 + t ^ 2))⁻¹ • (d + t • m)

/-- **Orthogonal crossing of one parallel class of facet planes.** Let $P \subset \mathbb{R}^3$
be a full-dimensional convex polytope with finitely many facets, and write $n_G$ for the outward
unit normal to a facet $G$: a unit vector perpendicular to the plane of $G$ that points out of
$P$. Fix a facet $F$ and a unit direction $d$ with $(d \cdot n_F) = 0$ such that
$(d \cdot n_G) \ne 0$ for every facet $G$ whose plane is not parallel to the plane of $F$. Then
the parallel class of $F$ consists of $F$ and at most one opposite facet, whose outward normal
is $-n_F$. The local direction path $\gamma(t) = (d + (t\,n_F))/(\sqrt{1 + t^{2}})$ lies on the
unit sphere, has $\gamma(0) = d$ and $\gamma'(0) = n_F$, and crosses the great circle
$S^2 \cap (n_F^{\perp})$ orthogonally at $t = 0$. There is $\delta > 0$ such that $\gamma(t)$ is
admissible (a unit vector parallel to no facet plane) for $0 < \lvert t \rvert < \delta$; on this
interval $(\gamma(t) \cdot n_F)$ has the sign of $t$, the corresponding product for an opposite
parallel facet has the reverse sign, and $(\gamma(t) \cdot n_G)$ has the same sign as
$(d \cdot n_G)$ for every facet $G$ not parallel to $F$.

Source: M. Hasan and A. Lubiw, *Equiprojective polyhedra*, CCCG 2003, pp. 47–50, §3, Lemma 3.1
and the paragraph following it on p. 49, including Figure 3(a)
(https://cccg.ca/proceedings/2003/33.pdf). -/
public theorem_wanted facet_plane_crossing
    (P : ConvexPolytope 3) (hP : P.IsFullDim)
    (hfin : {G : Set (E 3) | IsFacet P G}.Finite)
    (n : Set (E 3) → E 3)
    (hn_unit : ∀ G, IsFacet P G → ‖n G‖ = 1)
    (hn_orth : ∀ G, IsFacet P G → ∀ w ∈ vectorSpan ℝ G, ⟪n G, w⟫_ℝ = 0)
    (hn_out : ∀ G, IsFacet P G → ∀ x ∈ P.toSet, ∀ y ∈ G, ⟪n G, x - y⟫_ℝ ≤ 0)
    (F : Set (E 3)) (hF : IsFacet P F)
    (d : E 3) (hd : ‖d‖ = 1)
    (hdF : ⟪d, n F⟫_ℝ = 0)
    (hgen : ∀ G, IsFacet P G → vectorSpan ℝ G ≠ vectorSpan ℝ F →
      ⟪d, n G⟫_ℝ ≠ 0) :
    (∃ F₀ : Set (E 3), ∀ G : Set (E 3), IsFacet P G →
      vectorSpan ℝ G = vectorSpan ℝ F → G = F ∨ (G = F₀ ∧ n G = -n F)) ∧
    (∀ t, ‖directionPath d (n F) t‖ = 1) ∧
    (directionPath d (n F) 0 = d) ∧
    (deriv (directionPath d (n F)) 0 = n F) ∧
    (directionPath d (n F) 0 ∈ greatCircleSet 1 (tangentSubspace (n F)) ∧
      ∀ w ∈ tangentSubspace (n F), ⟪deriv (directionPath d (n F)) 0, w⟫_ℝ = 0) ∧
    ∃ δ, 0 < δ ∧ ∀ t, 0 < |t| → |t| < δ →
      IsAdmissible P (directionPath d (n F) t) ∧
      (0 < t → 0 < ⟪directionPath d (n F) t, n F⟫_ℝ) ∧
      (t < 0 → ⟪directionPath d (n F) t, n F⟫_ℝ < 0) ∧
      (∀ G, IsFacet P G → vectorSpan ℝ G = vectorSpan ℝ F → G ≠ F →
        (0 < t → ⟪directionPath d (n F) t, n G⟫_ℝ < 0) ∧
        (t < 0 → 0 < ⟪directionPath d (n F) t, n G⟫_ℝ)) ∧
      ∀ G, IsFacet P G → vectorSpan ℝ G ≠ vectorSpan ℝ F →
        (0 < ⟪d, n G⟫_ℝ → 0 < ⟪directionPath d (n F) t, n G⟫_ℝ) ∧
        (⟪d, n G⟫_ℝ < 0 → ⟪directionPath d (n F) t, n G⟫_ℝ < 0)

end MathlibExt.Geometry.FacetPlaneCrossingWanted
