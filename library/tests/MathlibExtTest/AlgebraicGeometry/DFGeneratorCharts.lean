/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFGeneratorCharts

open AlgebraicGeometry CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage

universe u

-- Equality after restriction of two generators gives equality on a common source chart.
example {X T : Scheme.{u}} (f : T ⟶ X) [HasInverseImage f] (A : MonoidSheaf X)
    {U U' : X.Etale} (a : Label A U) (b : Label A U') {V : T.Etale}
    (i : V ⟶ (etaleBaseChange f).obj U) (j : V ⟶ (etaleBaseChange f).obj U')
    (h : ((monoidPullback f).obj A).obj.map i.op (generator f A U a) =
      ((monoidPullback f).obj A).obj.map j.op (generator f A U' b)) (x : V.left) :
    ∃ (W : X.Etale) (r : W ⟶ U) (s : W ⟶ U'), A.obj.map r.op a = A.obj.map s.op b := by
  let P : Presentation f A V _ := ⟨U, a, i, h⟩
  let Q : Presentation f A V _ := ⟨U', b, j, rfl⟩
  obtain ⟨_, _, _, W, r, s, _, e, _⟩ := P.common Q x
  exact ⟨W, r, s, e⟩
