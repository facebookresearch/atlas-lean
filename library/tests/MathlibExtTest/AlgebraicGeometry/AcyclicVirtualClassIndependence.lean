/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.AcyclicVirtualClassIndependence
import MathlibExt.AlgebraicGeometry.AcyclicVirtualClassIndependence.BundleComparison

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AffineConeAtlas
open MathlibExt.AlgebraicGeometry.GeometricChowOperators
open MathlibExt.AlgebraicGeometry.POTVirtualPullback
open MathlibExt.AlgebraicGeometry.POTCylinder
open WantedExt.AlgebraicGeometry.AffinePOTVirtualClassWanted

-- The generic lift on an affine line has height one more, with no change in length.
example (R : CommRingCat.{0}) [IsNoetherianRing R] (x : Spec R) :
    ∃ y : Spec (.of (MvPolynomial (Fin 1) R)), projection 1 R y = x ∧
      Order.height y = Order.height x + 1 ∧ weight _ y = weight _ x := by
  have hc : Cylinder 1 (projection 1 R) := by
    refine ⟨AffineSpace.SpecIso (Fin 1) R, ?_⟩
    symm
    rw [← Iso.inv_comp_eq, AffineSpace.SpecIso_inv_over]
    rfl
  obtain ⟨t, ht⟩ := hc.lifts
  exact ⟨t x, (ht x).1, by simpa using (ht x).2.2.1, (ht x).2.2.2⟩

variable {B : Type} [CommRing B] [Algebra ℂ B] [IsNoetherianRing B]
  (P : Algebra.Extension.{0} ℂ B) (F : ConePresentation P)
  (poly : ∃ n : ℕ, Nonempty (P.Ring ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ))
  (pot : IsObstructionTheory F)

-- The new coordinates can be specified without changing the old atlas point's values.
omit [IsNoetherianRing B] in
include poly in
example {G : ConePresentation P} {c : ℕ}
    {μ : (Fin c → B) →ₗ[B] P.Cotangent} (a : AcyclicStabilization F G c μ)
    (D : Type) [CommRing D] [Algebra B D] (x : AtlasPoint F D) (v : (Fin c → B) →ₗ[B] D) :
    ∃ y : AtlasPoint G D, ∀ u w,
      coordinates G D y (a.negativeIso.symm (u, w)) = coordinates F D x u + v w := by
  let l := (coordinates F D x).coprod v ∘ₗ a.negativeIso.toLinearMap
  obtain ⟨y, hy⟩ := (atlas_iff poly a l).mpr ⟨x, by
    apply LinearMap.ext
    intro u
    simp [l, LinearMap.coprod_apply]⟩
  refine ⟨y, fun u w => ?_⟩
  rw [hy]
  simp [l, LinearMap.coprod_apply]

-- Stabilization of rank zero allows unrelated choices of splitting.
example (s : P.CotangentSpace →ₗ[B] (Fin F.zeroRank → B)) (hs : F.zeroMap ∘ₗ s = LinearMap.id)
    (D : ChowPullbackEquivalence (baseScheme (B := B)) (bundleScheme F)
      (bundleMap F) F.negativeRank)
    (J : ClosedCycleDescent (bundleScheme F) (coneMap F))
    (K : ClosedCycleDescent (bundleScheme (changeSplitting F s hs))
      (coneMap (changeSplitting F s hs))) :
    virtualClass F D J pot poly = virtualClass (changeSplitting F s hs) D K pot poly := by
  let a : AcyclicStabilization F (changeSplitting F s hs) 0 0 :=
    { negativeRank := rfl
      zeroRank := rfl
      negativeIso := LinearEquiv.prodUnique.symm
      zeroIso := LinearEquiv.prodUnique.symm
      differential := by
        apply LinearMap.ext
        intro x
        exact Prod.ext rfl (Subsingleton.elim _ _)
      negativeMap := by apply LinearMap.ext; intro x; exact (add_zero _).symm
      zeroMap := by apply LinearMap.ext; intro x; simp [changeSplitting]; rfl }
  exact acyclic_virtual_class_independence P F poly pot (changeSplitting F s hs) pot 0 0 a D D J K
