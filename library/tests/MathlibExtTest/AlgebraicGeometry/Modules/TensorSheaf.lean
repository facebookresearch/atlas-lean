/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.Modules.TensorSheaf

/-!
# Tensor sheaf computations

Test the augmentation in degree zero, the projection on a pair
of factors, and contraction on a triple.
-/

open CategoryTheory AlgebraicGeometry Scheme.Modules PiTensorProduct

variable {X : Scheme} (x : X) (M : X.Modules)

example (z : TensorPower (X.presheaf.stalk x) 0 ((stalk x).obj M)) :
    (unitStalkEquiv x).symm ((stalk x).map (tensorAug M) (tensorSheafStalk M 0 x z)) =
      TensorPower.zeroEquiv _ _ z := by
  rw [tensorAug_stalk, LinearEquiv.symm_apply_apply]

example (v : Fin 2 → (stalk x).obj M) :
    (stalk x).map (tensorProjection M 2) (tensorSheafStalk M 2 x (tprod _ v)) =
      exteriorSheafStalk M 2 x (_root_.exteriorPower.ιMulti _ 2 v) := by
  rw [tensorProjection_stalk, TensorPower.exteriorProjection_tprod]

example (l : M ⟶ SheafOfModules.unit X.ringCatSheaf) (v : Fin 3 → (stalk x).obj M) :
    (stalk x).map (tensorContract 2 l) (tensorSheafStalk M 3 x (tprod _ v)) =
      stalkForm x l (v 0) • tensorSheafStalk M 2 x (tprod _ (Fin.tail v)) := by
  rw [tensorContract_stalk, TensorPower.contract_tprod, _root_.map_smul]
