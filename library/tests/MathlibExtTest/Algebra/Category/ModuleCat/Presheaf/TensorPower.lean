/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Category.ModuleCat.Presheaf.TensorPower

/-!
# Projection on pure tensors

Test the exterior projection on a word of sections and the
degree-zero tensor restriction on the unit word.
-/

open CategoryTheory PiTensorProduct PresheafOfModules

universe u

variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  (M : PresheafOfModules.{u} (R ⋙ forget₂ _ _))

example (n : ℕ) (X : Cᵒᵖ) (a : Fin n → M.obj X) :
    (wedgeProjection n M).app X (tprod (R.obj X) a) = exteriorPower.ιMulti (R.obj X) n a :=
  TensorPower.exteriorProjection_tprod (R.obj X) (M.obj X) n a

example {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (tensorPower 0 M).map f (tprod (R.obj X) (@Fin.elim0 (M.obj X))) =
      tprod (R.obj Y) (@Fin.elim0 (M.obj Y)) := by
  refine (tensorPower_map_tprod 0 M f _).trans ?_
  exact congrArg (tprod (R.obj Y)) (funext fun i => Fin.elim0 i)
