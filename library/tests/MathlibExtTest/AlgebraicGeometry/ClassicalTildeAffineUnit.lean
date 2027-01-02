/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ClassicalTildeAffineUnit

/-!
# Tests for affine pullback of tilde modules
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
open MathlibExt.AlgebraicGeometry.AffineCoefficientModules
open scoped ChangeOfRings

universe u

variable (A B : CommRingCat.{u}) (f : A ⟶ B)

example : (classical_tilde_affine_pullback_source A B f).iso = pullbackTildeIso f := rfl

example (M : ModuleCat.{u} A) (x : M) :
    (tilde.isoTop ((ModuleCat.extendScalars f.hom).obj M)).inv.hom
      ((((classical_tilde_affine_pullback_source A B f).iso.hom.app M).app ⊤)
        ((globalPullbackUnit (Spec.map f) ((tilde.functor A).obj M))
          ((tilde.isoTop M).hom.hom x))) = (1 : B) ⊗ₜ[A,f.hom] x :=
  (classical_tilde_affine_pullback_source A B f).unit_eq M x
