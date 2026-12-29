/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFInverseArrows

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

example {X T : Scheme.{u}} {A : MonoidSheaf X} {D E : Structure A}
    (f : T ⟶ X) [HasInverseImage f] (h : D ⟶ E) :
    inverseArrow f (𝟙 D ≫ h) = inverseArrow f h := by
  rw [inverseArrow_comp, inverseArrow_id, Category.id_comp]
