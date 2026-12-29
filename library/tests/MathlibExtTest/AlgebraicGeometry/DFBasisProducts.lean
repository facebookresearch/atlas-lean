/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFBasisProducts

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

example {X T Y : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A}
    {f : T ⟶ X} [HasInverseImage f] {V : T.Etale}
    {a b : Label ((monoidPullback f).obj A) V} {p : Y ⟶ V.left}
    {P Q : Neighborhood ((p ≫ V.hom) ≫ f)}
    (s : D.BasisAt f a p P) (t : D.BasisAt f b p P) (i : Q ⟶ P) :
    ((s.restrict i).prod (t.restrict i)).target = ((s.prod t).restrict i).target :=
  (s.target_prod_restrict t i).trans ((s.prod t).target_restrict i).symm
