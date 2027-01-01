/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Comparison

open CategoryTheory CategoryTheory.MonoidalCategory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type u} [CommRing k] {X Y S : Cochains k}

example (R : X ⊗ S ⟶ X) (L : S ⊗ Y ⟶ Y) :
    (Balanced.isoLeft L (Iso.refl X) (R := R) (R' := R)
      (by intro p q j h x a; rfl)).hom =
      𝟙 _ := by
  rw [Balanced.isoLeft_hom]
  ext1 j
  apply Balanced.hom_ext R L
  intro p q h x y
  rw [Balanced.mapLeft_pair]
  rfl

example {C : DGCat k} {o : C} (T : DerivedTensorModel C o) (M : DGDerivedModules k C)
    (b : Balanced.Pairing (rightAction C o (T.action M.obj)) (T.action M.obj).map Y)
    [QuasiIso b.lift] :
    QuasiIso (nativeTransport T M (Iso.refl _) (by intro p q j h x a; rfl) b) := by
  unfold nativeTransport
  infer_instance
