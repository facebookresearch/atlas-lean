/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FiniteBundleComplementNull

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes MotivicBundleModels EffectiveMotivicComplexModels
open PointedMotivicModels PointedMotivicQuotients MotivicAffineQuotientModels
open FiniteBundleCycleRealization WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom

-- The section vanishes strictly, even for an auxiliary bundle of rank zero.
example {k : Type} [Field k]
    [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
    {D : CompositionSystem k} {G₀ : GraphSystem k}
    [CorrespondenceLaws D G₀] [CorrespondenceAdditivity D G₀]
    {P : SmoothProductSystem k} {A : StandardSchemes P} (R : RepresentableSystem D G₀)
    (N : NisTensorSystem k) (Q : PointedSimplicialModuleFunctor k) (H : ModuleSectionSystem Q)
    (X : SmoothScheme k) (M L : X.scheme.left.Modules) (d n : ℕ)
    (G : BundleGeometry X M d) (G_L : BundleGeometry X L 0)
    (S : BundleGeometry X (M ⊞ L) n)
    (φ : (M ⊞ L) ≅ SheafOfModules.free (R := X.scheme.left.ringCatSheaf) (Fin n))
    (C : ∀ z : G.RelativeGenerator, CycleGeometry A G G_L S φ z)
    (V : ModuleCat.{1} ℤ) (z : RelativeCoefficientCycles G V) :
    representedMap G_L.complementInclusion ≫
        coefficientMap (D₀ := D) (G₀ := G₀) (R := R) A G G_L S φ N Q H C V z =
      zeroMap (representedPointed G_L.complement)
        (affineK (D := D) (G := G₀) (A := A) (R := R) N Q n V) :=
  (native_finite_bundle_complement_null (R := R) N Q H X M L d 0 n G G_L S φ C V z).null
