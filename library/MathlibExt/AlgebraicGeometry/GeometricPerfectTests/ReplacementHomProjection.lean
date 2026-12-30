/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.CochainPullback
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.HomFibration

/-! # The Hom projection for pointwise replacements is a degreewise surjective quasi-isomorphism -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels

namespace MathlibExt.CategoryTheory.DGModuleConeShiftModels

universe u
variable {k : Type u} [CommRing k] {Q C : DGCat k}
    (F : EnrichedFunctor (Cochains k) Q (RightModule k C))
    (R : ∀ x : Q, ModuleReplacement (F.obj x))

/-- The projection forgets the compatible lifted homogeneous module map and retains the
original source morphism. -/
abbrev replacementHomProjection (x y : Q) :=
  pullback.fst (F.map x y ≫ homPrecompose (R x).augmentation (F.obj y))
    (homPostcompose (R x).module (R y).augmentation)

/-- The pullback projection on Hom complexes is a surjective quasi-isomorphism for any
choice of objectwise module replacements, without increasing the object universe. -/
theorem replacementHomProjection_trivial (x y : Q) :
    (∀ n, Function.Surjective ((replacementHomProjection F R x y).f n)) ∧
      QuasiIso (replacementHomProjection F R x y) := by
  obtain ⟨hs, hq⟩ := homPostcompose_trivial (R x).cofibrant (R y).augmentation
    (R y).trivialFibration
  exact CochainComplex.surjective_quasiIso_pullback _ _ hq hs

end MathlibExt.CategoryTheory.DGModuleConeShiftModels
