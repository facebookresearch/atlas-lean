/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Transport

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.IndSheafResolutions

variable {C : Type*} [Category.{0} C] (T : Ind C ⥤ Ind C)
  (α : 𝟭 C ⋙ Ind.yoneda ⟶ Ind.yoneda ⋙ T) [T.IsLeftKanExtension α]

include α in
example : T.Full ∧ T.Faithful := fully_faithful T α

include α in
example (Y : Ind C) : T.essImage Y :=
  lift_presentation T α Y fun i => ⟨Y.presentation.F.obj i, ⟨Iso.refl _⟩⟩

include α in
example [Abelian C] [Abelian (Ind C)] : PreservesFiniteLimits T ∧ PreservesFiniteColimits T :=
  ⟨left_exact T α, right_exact T α⟩
