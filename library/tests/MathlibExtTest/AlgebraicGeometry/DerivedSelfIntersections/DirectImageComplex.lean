/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.DirectImageComplex

/-!
# First differential of a direct image complex

For successive closed immersions and a tensor presentation of the first, check
stalkwise exactness in degree one and vanishing of the first differential
after scalar extension to the original stalk.
-/

open CategoryTheory AlgebraicGeometry Scheme.Modules
open MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

variable {X S Y : Scheme} {r : X ⟶ S} [IsClosedImmersion r] {L : S.Modules}
    {l : L ⟶ SheafOfModules.unit S.ringCatSheaf}
    (h : TensorPresentation r l) (j : S ⟶ Y) [IsClosedImmersion j]

example (y : Y) :
    (((stalk y).mapHomologicalComplex _).obj (h.directComplex j)).ExactAt 1 :=
  h.exact_directComplex j y 0

example (x : X) :
    (ModuleCat.extendScalars ((r ≫ j).stalkMap x).hom).map
      ((stalk ((r ≫ j) x)).map ((h.directComplex j).d 1 0)) = 0 :=
  h.differential_zero j 0 x
