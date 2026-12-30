/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes
import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.HilbertTangentTransfer
import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.SmoothAtRationalPoints

@[expose] public section

/-!
# Fogarty smoothness for the Hilbert scheme of surface points

The given universal family identifies deformations with maps into the
representative. On each affine open use the lifting property and tangent
dimension of the framed matrix description to prove smoothness.

Source: J. Fogarty, Algebraic Families on an Algebraic Surface,
Amer. J. Math. 90 (1968), 511--521, Theorem 2.4.
https://doi.org/10.2307/2373541
-/

namespace WantedExt.AlgebraicGeometry.SurfaceHilbertSmoothness

open CategoryTheory _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

/-- **Fogarty's smoothness of Hilbert schemes of points on a surface.** Let $k$ be an algebraically
closed field of characteristic zero and $X$ a projective, geometrically irreducible $k$-scheme that
is proper and smooth of relative dimension two over $k$. For every $n$, any proper $k$-scheme $H$
with a universal family of length-$n$ closed subschemes of $X$ (`HilbertPointsModel X n`) is smooth
of relative dimension $2n$ over $k$. -/
public theorem hilbertPoints_smooth
    (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (.of k))) [IsProper X.hom]
    [SmoothOfRelativeDimension 2 X.hom] [GeometricallyIrreducible X.hom]
    (hproj : IsProjective X) (n : ℕ) (M : HilbertPointsModel X n) :
    SmoothOfRelativeDimension (2 * n) M.H.hom := by
  have := M.proper
  suffices ∀ (A : CommRingCat.{u}) (j : Spec A ⟶ M.H.left) [IsOpenImmersion j],
      SmoothOfRelativeDimension (2 * n) (j ≫ M.H.hom) by
    refine HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension (2 * n))
      M.H.left.affineCover fun i ↦ ?_
    apply HasRingHomProperty.appTop (@SmoothOfRelativeDimension (2 * n))
    exact @this _ _ (M.H.left.affineCover.map_prop i)
  intro A j hj
  let r := (Scheme.Spec.preimage (j ≫ M.H.hom)).unop
  let := r.hom.toAlgebra
  have he : j ≫ M.H.hom = Spec.algebraMap k A :=
    (Scheme.Spec.map_preimage (j ≫ M.H.hom)).symm
  let u : testSpec k A ⟶ M.H := Over.homMk j he
  have : IsOpenImmersion u.left := hj
  have : Algebra.FiniteType k A := by
    rw [← RingHom.finiteType_algebraMap]
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap k A))).mp
    change LocallyOfFiniteType (Spec.algebraMap k A)
    rw [← he]
    infer_instance
  have hl : LiftsArtin k A := by
    intro R B _ _ _ _ _ _ _ _ q hq hn a
    exact lift_on_chart M hproj u q hq hn a
  rw [he]
  apply hl.smoothOfRelativeDimension
  intro e
  obtain ⟨c⟩ := M.nonempty_surfaceChart hproj (testMap e ≫ u)
  exact c.finrank_pointDerivations

end WantedExt.AlgebraicGeometry.SurfaceHilbertSmoothness
