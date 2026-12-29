/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Preservation

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.IndSheafResolutions

example {C D : Type*} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
    [Abelian (Ind C)] [Abelian (Ind D)] {b : C ⥤ D} [PreservesFiniteLimits b]
    (T : Ind C ⥤ Ind D) [T.Additive] (α : b ⋙ Ind.yoneda ⟶ Ind.yoneda ⋙ T)
    [T.IsLeftKanExtension α] {X Y : CochainComplex (Ind C) ℤ}
    [X.IsKInjective] [Y.IsKInjective] (f : X ⟶ Y) [QuasiIso f] :
    QuasiIso ((T.mapHomologicalComplex (.up ℤ)).map f) := by
  apply preserves_adapted T α _ _ f inferInstance
  all_goals
    intro A hA _ g
    exact ⟨CochainComplex.IsKInjective.homotopyZero g hA⟩
