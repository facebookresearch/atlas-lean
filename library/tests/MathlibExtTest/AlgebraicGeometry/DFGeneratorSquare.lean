/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFGeneratorSquare

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts

example {X T : Scheme.{u}} {A : MonoidSheaf X} (D : Structure A)
    (f : T ⟶ X) [HasInverseImage f] (U : X.Etale) (a : Label A U) :
    pullbackSection (projection f U) ((D.chart U).sectionMap a) ≫ (D.generatorIso f U a).hom =
      D.inverseSection f (generator f A U a) :=
  (D.inverseData f).section_eq U a
