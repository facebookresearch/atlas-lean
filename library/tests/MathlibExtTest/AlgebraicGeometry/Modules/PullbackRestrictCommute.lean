/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.AlgebraicGeometry.Modules.PullbackRestrictCommute

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

variable {X X' U W : Scheme.{u}} (p : X' ⟶ X) (k : W ⟶ X') [IsOpenImmersion k]
  (i : U ⟶ X) [IsOpenImmersion i] (pW : W ⟶ U) (h : k ≫ p = pW ≫ i)

example (F : X.Modules) :
    ((Scheme.Modules.pullback p ⋙ Scheme.Modules.restrictFunctor k).obj F) ≅
      ((Scheme.Modules.restrictFunctor i ⋙ Scheme.Modules.pullback pW).obj F) :=
  Scheme.pullbackRestrictCommuteIso p k i pW h F

#check @Scheme.pullbackRestrictCommuteIso_unit
