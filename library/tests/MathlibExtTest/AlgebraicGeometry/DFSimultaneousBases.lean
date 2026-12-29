/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFSimultaneousBases

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

example {X T Y : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A}
    {f : T ⟶ X} [HasInverseImage f] {V : T.Etale}
    {b : Label ((monoidPullback f).obj A) V} {p : Y ⟶ V.left}
    {P Q R : Neighborhood ((p ≫ V.hom) ≫ f)}
    (s : D.BasisAt f b p P) (i : Q ⟶ P) (j : R ⟶ Q) :
    ((s.restrict i).restrict j).target = (s.restrict (j ≫ i)).target := by
  rw [(s.restrict i).target_restrict, s.target_restrict, s.target_restrict]
