/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFPresentedSections

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

example {X T Y : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A}
    {f : T ⟶ X} [HasInverseImage f] {V : T.Etale} {p : Y ⟶ V.left}
    {b : Label ((monoidPullback f).obj A) V} (s : D.Basis f b p)
    (h : ¬IsUnit s.src.weight) : ¬IsIso (D.inverseSection f b) := by
  intro he
  exact h s.isUnit_weight
