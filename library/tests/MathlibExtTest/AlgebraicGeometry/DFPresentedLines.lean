/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFPresentedLines

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

example {X T Y Z : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A}
    {f : T ⟶ X} [HasInverseImage f] {V : T.Etale} {p : Y ⟶ V.left}
    {b : Label ((monoidPullback f).obj A) V} (s t : D.Basis f b p) (a : Z ⟶ Y) :
    (t.pull a rfl).vec = a.appTop (s.ratio t) • (s.pull a rfl).vec := by
  rw [← t.vec_pull, s.vec_change t, TestSection.res_smul, s.vec_pull]
