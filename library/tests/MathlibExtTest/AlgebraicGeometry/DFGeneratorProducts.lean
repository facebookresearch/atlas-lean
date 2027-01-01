/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFGeneratorProducts

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

example {X T : Scheme.{u}} {A : MonoidSheaf X} (D : Structure A)
    (f : T ⟶ X) [HasInverseImage f] (U : X.Etale) :
    (D.generatorIso f U 1).inv ≫ (pullback (projection f U)).map (D.chart U).unit.hom ≫
      (pullbackStructureModuleIso (projection f U)).hom =
    eqToHom (congrArg (D.inverseLine f (V := (etaleBaseChange f).obj U))
      (map_one (generator f A U))) ≫ (D.inverseUnit f ((etaleBaseChange f).obj U)).hom := by
  rw [← D.generator_unit, Iso.inv_hom_id_assoc]
