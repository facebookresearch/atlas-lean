/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFPresentedLabels

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

example {X T Y Z : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A}
    {f : T ⟶ X} [HasInverseImage f] {V : T.Etale} {p : Y ⟶ V.left}
    {b : Label ((monoidPullback f).obj A) V} {s t : D.Framed ((p ≫ V.hom) ≫ f)}
    (h : Presents f b p s.toRepresentative) (k : Presents f b p t.toRepresentative)
    (a : Z ⟶ Y) :
    (s.pull a (Category.assoc a _ _).symm).Comparable
      (t.pull a (Category.assoc a _ _).symm) := by
  apply Framed.comparable_of_image f (a ≫ p ≫ V.hom)
  have h' := Above.pull h a rfl
  have k' := Above.pull k a rfl
  unfold Above at h' k'
  exact h'.trans k'.symm
