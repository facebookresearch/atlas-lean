/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.CartesianLineCoordinates

/-!
# Tests for affine coordinates on cartesian modules
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open StackCycleGeometry StackFibreModels StackAffineModules StackVectorBundles

variable {S : Scheme.{0}} {X : Stack S}

open Sections

example (M : VectorModule X 1) (a : AffinePoint X) (m n : M.val.presheaf.obj (op a))
    (h : (affineModel M.property a).coord (𝟙 _) ((eval M.val a).symm m) =
      (affineModel M.property a).coord (𝟙 _) ((eval M.val a).symm n)) : m = n :=
  (eval M.val a).symm.injective ((affineModel M.property a).inj _ h)

example (M : VectorModule X 0) (a : AffinePoint X) {t : Total X} (f : t ⟶ a.obj)
    (s : Sections M.val t) :
    (affineModel M.property a).coord f s ≫ (affineModel M.property a).proj = f.base.left :=
  (affineModel M.property a).over _ _
