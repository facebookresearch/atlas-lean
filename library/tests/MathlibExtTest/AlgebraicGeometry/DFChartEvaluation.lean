/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFChartEvaluation

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

open Opposite TestSection MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

example {X Y : Scheme.{u}} {A : MonoidSheaf X} (D : Structure A)
    {U W : X.Etale} (i : W ⟶ U) (a : Label A U) (q : Y ⟶ W.left) :
    D.readSection i rfl q rfl (eval (q ≫ i.left) le_rfl (value ((D.chart U).sectionMap a))) =
      eval q le_rfl (value ((D.chart W).sectionMap (A.obj.map i.op a))) := by
  rw [D.read_eval, D.move_section]
