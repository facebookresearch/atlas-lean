/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IntermediateExtension.Lift

/-! # The identity functor detects the comparison from the identity span -/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.IntermediateExtension

variable {A I : Type*} [Category* A] [Abelian A] [Category* I]

example (J : I ⥤ A) :
    ∃ α : J ≅ J, ∀ i, α.hom.app i = 𝟙 (J.obj i) :=
  isoOfSpans (𝟭 A) J J (Iso.refl _)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    fun i => ⟨J.obj i, 𝟙 _, 𝟙 _, inferInstance, Category.id_comp _⟩
