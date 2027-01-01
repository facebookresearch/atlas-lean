/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IntermediateExtension.Heart

/-! # Products in a heart and monomorphisms and epimorphisms under a t-exact functor -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open MathlibExt.AlgebraicGeometry.IntermediateExtension

variable {C D : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (t : TStructure C) (s : TStructure D) (F : C ⥤ D)
  [F.CommShift ℤ] [F.IsTriangulated] [F.TExact t s]
  {A B : t.heart.FullSubcategory} (f : A ⟶ B)

example : HasBinaryProduct A B := by
  have := heartProducts t
  infer_instance

example [Mono f] : Mono ((onHeart t s F).map f) := inferInstance

example [Epi f] : Epi ((onHeart t s F).map f) := inferInstance
