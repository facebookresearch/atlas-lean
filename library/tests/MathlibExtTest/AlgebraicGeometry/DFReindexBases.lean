/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFReindexBases

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

open TestSection

example {X T Y : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A}
    {f : T ⟶ X} [HasInverseImage f] {V W : T.Etale} (i : W ⟶ V)
    (b : Label ((monoidPullback f).obj A) V) (p : Y ⟶ W.left)
    (s : D.Basis f (((monoidPullback f).obj A).obj.map i.op b) p) :
    TestSection.map p (D.inverseReindex f i b).hom
      (factor i.left p rfl (s.up i rfl rfl).vec) = s.vec := by
  simpa only [eqToHom_refl, Category.comp_id] using s.reindex_apply i (b := b) rfl rfl
