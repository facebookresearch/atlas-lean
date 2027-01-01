/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.CompatiblePair
import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ReplacementHomProjection

/-! # Pullbacks over a ring and Hom lifting over the lifted integer ring -/

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels

universe u

-- The coefficient pullback does not require commutative multiplication.
open CochainComplex.CompatiblePair in
example {R : Type u} [Ring R] {A B X : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : A ⟶ X) (g : B ⟶ X) : IsPullback (fst f g) (snd f g) f g :=
  isPullback f g

private abbrev K := LargeScalar ℤ

variable {C : DGCat K} {A B : RightModule K C} (P : DGDerivedModules K C)
    (q : A ⟶ B) (hq : IsModuleTrivialFibration q)

-- A negative-degree primitive lifts with both equations, not merely up to a boundary.
example (z : DGHom K (-2 + 1) P.obj A) (hz : dgDifferential K (-2 + 1) z = 0)
    (b : DGHom K (-2) P.obj B)
    (hb : (homPostcompose P.obj q).f (-2 + 1) z = dgDifferential K (-2) b) :
    ∃ a : DGHom K (-2) P.obj A, dgDifferential K (-2) a = z ∧
      (homPostcompose P.obj q).f (-2) a = b :=
  homPostcompose_primitive_lift (n := -2) P.property q hq z hz b hb

-- No field instance or chosen resolution of every module is needed for the Hom projection.
example {Q : DGCat K} (F : EnrichedFunctor (Cochains K) Q (RightModule K C))
    (R : ∀ x : Q, ModuleReplacement (F.obj x)) (x y : Q) :
    Function.Surjective ((replacementHomProjection F R x y).f 7) ∧
      QuasiIso (replacementHomProjection F R x y) :=
  ⟨(replacementHomProjection_trivial F R x y).1 7, (replacementHomProjection_trivial F R x y).2⟩
