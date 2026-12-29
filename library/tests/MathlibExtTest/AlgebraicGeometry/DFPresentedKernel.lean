/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFPresentedKernel

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

example {X T : Scheme.{u}} {A : MonoidSheaf X} (D : Structure A)
    (f : T ⟶ X) [HasInverseImage f] {V : T.Etale}
    (b : Label ((monoidPullback f).obj A) V) [IsIso (D.inverseSection f b)] : b = 1 :=
  D.inverse_trivial_kernel f b ⟨(asIso _).symm, IsIso.hom_inv_id _⟩
