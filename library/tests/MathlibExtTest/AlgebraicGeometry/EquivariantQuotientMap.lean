/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.EquivariantQuotientMap

/-! # Transporting a quotient point and its restriction back to the original torsor -/

open CategoryTheory CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open AlgebraicGeometry.StackCycleGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.AlgebraicEquivariantChowModels
open WantedExt.AlgebraicGeometry.EquivariantCharacterSources

variable {X Y T V : Over base} [actX : ModObj Gm X] [actY : ModObj Gm Y]
  (Q : EquivariantSource X) (R : EquivariantSource Y) (f : X ⟶ Y)
  (hf : γ[Gm,X] ≫ f = (Gm ◁ f) ≫ γ[Gm,Y]) (x : Q.quotient.stack.Fibre T)

-- In the original torsor coordinates the target map is exactly postcomposition by f.
example :
    let M := actual_equivariant_quotient_map Q R f hf
    ((M.fibre T).hom.app x).iso.inv ≫
      ((R.quotient.fibre T).functor.obj ((component M.map T).obj x)).map =
        ((Q.quotient.fibre T).functor.obj x).map ≫ f := by
  intro M
  apply (cancel_epi ((M.fibre T).hom.app x).iso.hom).mp
  rw [Iso.hom_inv_id_assoc]
  exact ((M.fibre T).hom.app x).target.symm

-- The comparison after restriction recovers the target projection even for non-identity tests.
set_option backward.isDefEq.respectTransparency false in
example (a : V ⟶ T) :
    let M := actual_equivariant_quotient_map Q R f hf
    let y := (component M.map T).obj x
    ((M.fibre V).hom.app ((pull Q.quotient.stack a).obj x)).iso.hom ≫
      (Q.quotient.restriction a x).iso.hom ≫ (Q.quotient.reindex a x).original Gm ≫
      ((M.fibre T).hom.app x).iso.inv =
    ((R.quotient.fibre V).functor.map
      ((Cat.Hom.toNatIso (M.map.naturality a.op.toLoc)).hom.app x)).iso.hom ≫
      (R.quotient.restriction a y).iso.hom ≫ (R.quotient.reindex a y).original Gm := by
  intro M y
  apply (cancel_mono ((M.fibre T).hom.app x).iso.hom).mp
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, Category.assoc]
  exact M.reindex a x
