/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFEtaleTestRefinements

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage

universe u

-- Compatibility through a third label is preserved by arbitrary base change.
example {X Y Z : Scheme.{u}} {p : Y ⟶ X} {A : MonoidSheaf X}
    {b c d : Representative A p} (h : b.Related c) (k : d.Related c) (a : Z ⟶ Y) :
    (b.pull a (rfl : a ≫ p = _)).Related (d.pull a rfl) :=
  (h.trans k.symm).pull a rfl
