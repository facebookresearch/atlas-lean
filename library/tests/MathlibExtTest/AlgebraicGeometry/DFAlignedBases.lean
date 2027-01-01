/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFAlignedBases

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

example {X T Y : Scheme.{u}} {A : MonoidSheaf X} {f : T ⟶ X} [HasInverseImage f]
    {V : T.Etale} {p : Y ⟶ V.left} {P : Neighborhood ((p ≫ V.hom) ≫ f)}
    {b : Label ((monoidPullback f).obj A) V} {x : Label A P.1}
    (h : Presents f b p ⟨P, x⟩) :
    Presents f (b * b) p ⟨P, x ^ 2⟩ := by
  rw [pow_two]
  exact presents_mul h h
