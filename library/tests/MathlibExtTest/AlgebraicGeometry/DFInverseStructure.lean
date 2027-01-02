/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFInverseStructure

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts

example {X T : Scheme.{u}} {A : MonoidSheaf X} (D : Structure A)
    (f : T ⟶ X) [HasInverseImage f] {V W : T.Etale} (i : W ⟶ V)
    (b : Label ((monoidPullback f).obj A) V) :
    pullbackSection i.left (D.inverseSection f b) ≫ (D.inverseReindex f i b).hom =
      D.inverseSection f (((monoidPullback f).obj A).obj.map i.op b) :=
  (D.inverseStructure f).reindex_section i b
