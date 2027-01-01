/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFInverseUnit

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

open TestSection
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

example {X T Y : Scheme.{u}} {A : MonoidSheaf X} (D : Structure A)
    (f : T ⟶ X) [HasInverseImage f] {V : T.Etale} {p : Y ⟶ V.left}
    (P : Neighborhood ((p ≫ V.hom) ≫ f)) :
    TestSection.map p (D.inverseUnit f V).inv (one p) = (BasisAt.unit D f P).target := by
  rw [← BasisAt.unit_apply D f P, ← TestSection.map_comp, Iso.hom_inv_id, TestSection.map_id]
