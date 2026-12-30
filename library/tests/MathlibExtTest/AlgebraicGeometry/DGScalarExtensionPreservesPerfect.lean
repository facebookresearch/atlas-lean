/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGScalarExtensionPreservesPerfect
import MathlibExt.CategoryTheory.DGPerfectExtension.ImageAttachments

/-!
# Scalar extension on finite cells and their derived retracts

The first example uses a closed degree-one attaching map that need not be zero. The second assumes
a splitting in the localized category. The last uses the theorem to obtain the induced extension on
perfect modules without a separate preservation hypothesis.
-/

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels MathlibExt.DGPerfectExtension

universe u
variable {k : Type u} [CommRing k] {C D : DGCat k} {f : C ⟶ D} {R : RestrictionModel f}

example (U V : FiniteCellDG C) (g : DGHom k 1 V.obj U.obj) (hg : dgDifferential k 1 g = 0) :
    IsCofibrantModule (cellModule (C := C) ⟨DGTwistedObject.extension U.obj V.obj g hg,
      U.property.extension V.property hg⟩) :=
  cell_cofibrant _

example (L : ExtensionModel f R) (M : DGDerivedModules k C) (P : FiniteCellDG C)
    (i : (loc C).obj M.obj ⟶ (loc C).obj (cellModule P))
    (r : (loc C).obj (cellModule P) ⟶ (loc C).obj M.obj) (hir : i ≫ r = 𝟙 _) :
    IsPerfectModule D (L.functor.obj M).obj :=
  dg_scalar_extension_preserves_perfect k C D f R L M ⟨P, i, r, hir⟩

example (L : ExtensionModel f R) (M : PerfectDGCategory C) :
    ((perfectExtension L (dg_scalar_extension_preserves_perfect k C D f R L)).obj M).obj =
      (L.functor.obj ((perfectToCofibrant C).obj M)).obj :=
  perfectExtension_object _ _ _
