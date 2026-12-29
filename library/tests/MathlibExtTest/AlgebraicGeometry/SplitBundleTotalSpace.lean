/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SplitBundleTotalSpace

/-! # Base change of a split total space -/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GeneralModuleTotalSpaces

variable {X Z : Scheme.{0}} [IsIntegral Z] (f : Z ⟶ X)

-- Rank zero uses the empty family of coordinates.
example (V : TotalSpace X (SheafOfModules.free (R := X.ringCatSheaf) (Fin 0))) :
    IsIntegral (pullback f V.projection) := by
  simpa using V.isIntegral_pullback_of_split (Iso.refl _) f (𝟙 _) (𝟙 _) (Category.id_comp _)

-- A complement need not have a chosen frame of its own.
example {M L : X.Modules} {n : ℕ} (V : TotalSpace X L)
    (φ : (M ⊞ L) ≅ SheafOfModules.free (R := X.ringCatSheaf) (Fin n)) :
    IsIntegral (pullback f V.projection) := by
  simpa using V.isIntegral_pullback_of_split (Iso.refl _) f
    (biprod.inr ≫ φ.hom) (φ.inv ≫ (biprod.snd : M ⊞ L ⟶ L)) (by simp)
