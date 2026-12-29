/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFChartSections

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

example {X : Scheme.{u}} {A : MonoidSheaf X} (D : Structure A) {U V W : X.Etale}
    {a : Label A U} {b : Label A V} {c : Label A W} (i : V ⟶ U) (j : W ⟶ V)
    (h : A.obj.map i.op a = b) (k : A.obj.map j.op b = c)
    {s : D.Sections a} (hs : IsFrameOn s ⊤) :
    IsFrameOn (D.move (j ≫ i)
      (by rw [MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.mapComposition, h, k]) s :
        D.Sections c) ⊤ := by
  rw [← D.move_move i j h k]
  exact D.move_frame _ _ (D.move_frame _ _ hs)
