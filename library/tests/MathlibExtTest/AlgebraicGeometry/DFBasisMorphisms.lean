/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFBasisMorphisms

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

example {X T Y : Scheme.{u}} {A : MonoidSheaf X} {D E F : Structure A}
    {f : T ⟶ X} [HasInverseImage f] {V : T.Etale} {p : Y ⟶ V.left}
    {b : Label ((monoidPullback f).obj A) V}
    (g : D ⟶ E) (h : E ⟶ F) (s : D.Basis f b p) :
    TestSection.map p (arrowIso f (g ≫ h) b).hom s.vec =
      TestSection.map p (arrowIso f h b).hom
        (TestSection.map p (arrowIso f g b).hom s.vec) := by
  rw [Basis.arrow_apply, Basis.arrow_apply, Basis.arrow_apply, Basis.image_comp]
