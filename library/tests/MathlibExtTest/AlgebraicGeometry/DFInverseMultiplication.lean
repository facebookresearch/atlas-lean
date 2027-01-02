/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFInverseMultiplication

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

open TestSection

example {X T Y : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A}
    {f : T ⟶ X} [HasInverseImage f] {V : T.Etale}
    {a b : Label ((monoidPullback f).obj A) V} {p : Y ⟶ V.left}
    {P : Neighborhood ((p ≫ V.hom) ≫ f)}
    (s : D.BasisAt f a p P) (t : D.BasisAt f b p P) (r : Γ(Y, ⊤)) :
    TestSection.map p (D.inverseMultiplication f a b).hom (pair s.target (r • t.target)) =
      r • (s.prod t).target := by
  rw [pair_smul_right, TestSection.map_smul, s.mult_apply]
