/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFFrameRatios

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure.Framed

example {X Y : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A} {p : Y ⟶ X}
    {s t : D.Framed p} (e : s.Comparable t) (e' : t.Comparable s) (h : s.Comparable s) :
    s.scalar t e * t.scalar s e' = 1 :=
  (scalar_trans e e' h).trans (scalar_eq h (Ratio.refl s))
