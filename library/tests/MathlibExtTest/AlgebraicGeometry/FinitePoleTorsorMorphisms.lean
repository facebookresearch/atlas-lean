/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FinitePoleTorsorMorphisms

/-!
# Tests for maps of finite-pole torsors
-/

open CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry
open AnalyticGroupTorsorSites AnalyticBundlePrestackModels AnalyticBundleModifications
open AnalyticMeromorphicCoordinates AffinoidTorsorAlgebraizationModels
open MeromorphicCoefficientCompletion MeromorphicTorsorCompletion

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.FinitePoleTorsorMorphisms

variable (p : ℕ) (E : Type) [Field E] (G : Over (Spec (.of E))) [GrpObj G]
  [IsAffineHom G.hom] [Smooth G.hom] [GeometricallyConnected G.hom]
  (H : ∀ V : ESpace p E, GroupDescent p E G V) (P : PullbackPreservation p E G H)
  {X D : ESpace p E} (d : D ⟶ X) (U : Puncture p E d) (Q : PoleChart p E d U)
  (A : Algebraization p E G H Q.space) (h : IsUnit (sectionMap p E Q.puncture.map Q.parameter))

/-- An endomorphism of a finite-pole torsor that is the identity on the test of every space over the
puncture is the identity. -/
example (hi : Function.Injective (puncturedMap p E d U Q h)) (N : Bundles p E G H X)
    (tests : ∀ Z : Site p E Q.puncture.space, FinitePoleTest p E d U Q Z)
    (a : (finitePoleActions p E G H P d U Q A).obj N ⟶ (finitePoleActions p E G H P d U Q A).obj N)
    (ha : ∀ Z x, a.val.hom.app (op (tests Z).test) x = x) : a = 𝟙 _ :=
  finitePoleActions_hom_ext p E G H P d U Q A h hi tests a (𝟙 _) fun Z ↦
    ConcreteCategory.hom_ext _ _ (ha Z)

/-- A map to the spectrum of the finite-pole ring is determined by its composite to that of the
coefficient ring. -/
example {Z : Over (Spec (.of E))} (f g : Z ⟶ finitePoleScheme p E d U Q)
    (hfg : f ≫ finitePoleBaseMap p E d U Q = g ≫ finitePoleBaseMap p E d U Q) : f = g :=
  (cancel_mono _).1 hfg

end MathlibExtTest.AlgebraicGeometry.FinitePoleTorsorMorphisms
