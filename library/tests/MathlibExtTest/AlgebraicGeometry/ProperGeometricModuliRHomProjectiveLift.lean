/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomProjectiveLift
import MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomNativeLargeModuleEndomorphismIsomorphism

/-! # Values, action and endomorphisms after a coefficient lift -/

open CategoryTheory Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts
open WantedExt.AlgebraicGeometry.ProperGeometricModuliRHomWanted

universe u

variable (k : Type u) [CommRing k] (C : CochainLiftModel k) (T : DGCat k)

-- Representables need no cofibrancy hypothesis. The lifted value is the original Hom complex
-- with its coefficients lifted, not just an object quasi-isomorphic to it.
example (x y : T) :
    let L := native_large_projective_module_lift k C T ⟨dgRepresentable k y⟩
      (isCofibrantModule_dgRepresentable y)
    L.module.obj.toEnrichedFunctor.obj (op (ULift.up x)) =
      (largeCochainLift k).obj (dgHomComplex k x y) := by
  intro L
  exact L.value_eq (op x)

variable (M : RightModule k T) (h : IsCofibrantModule M)

local notation "L" => native_large_projective_module_lift k C T M h

-- An arbitrary arrow of negative degree acts on the lifted vector with the original sign.
example {x y : Tᵒᵖ} (a : DGHom k (-3) x y) (v : Fiber M x 1) :
    act (L).module.obj (x := index C x) (y := index C y) (p := -3) (ULift.up a)
      (show 1 + (-3) = -2 by decide) (ULift.up v) =
        ULift.up (act M a (show 1 + (-3) = -2 by decide) v) :=
  liftModule_act C M a _ v

-- The endomorphism comparison applies to this construction without a separate lift assumption.
example : IsIso (L).endomorphismMap :=
  native_large_module_endomorphism_isomorphism k C T M (L)
