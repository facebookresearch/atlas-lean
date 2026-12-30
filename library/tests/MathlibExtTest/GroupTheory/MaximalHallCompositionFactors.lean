/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MaximalHallCompositionFactors

open MathlibExt.GroupTheory.MaximalHallCompositionFactorsKourovka17Problem92Wanted

example : maximalHallCompositionFactorsOccur := maximalHallCompositionFactorsOccur_holds

example : ∃ (G : Type) (_ : Group G) (_ : Finite G), IsMaximalHallNonsoluble G ∧
    IsCompositionFactor G (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) :=
  maximalHallCompositionFactorsOccur_holds.1

example : ∃ (G : Type) (_ : Group G) (_ : Finite G), IsMaximalHallNonsoluble G ∧
    IsCompositionFactor G (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11)) :=
  maximalHallCompositionFactorsOccur_holds.2.1

example : ∃ (G : Type) (_ : Group G) (_ : Finite G), IsMaximalHallNonsoluble G ∧
    IsCompositionFactor G (Matrix.ProjectiveSpecialLinearGroup (Fin 5) (ZMod 2)) :=
  maximalHallCompositionFactorsOccur_holds.2.2
