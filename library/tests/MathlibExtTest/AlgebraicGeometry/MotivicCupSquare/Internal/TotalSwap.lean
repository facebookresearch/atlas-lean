/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal.TotalSwap

/-!
# Tests for the signed swap of the total complex of a bifunctor

The swap has the Koszul sign: it changes the sign when both degrees are odd, and only then. In
negative degrees the sign is the same.
-/

open CategoryTheory HomologicalComplex MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {T : C ⥤ C ⥤ D} [T.Additive] [∀ X, (T.obj X).Additive] (β : T ⟶ T.flip)
  (K L : CochainComplex C ℤ) [HasMapBifunctor K L T (.up ℤ)] [HasMapBifunctor L K T (.up ℤ)]

example : ιMapBifunctor K L T (.up ℤ) 1 1 2 rfl ≫ (totalSwap (.up ℤ) β K L).f 2 =
    -((β.app (K.X 1)).app (L.X 1) ≫ ιMapBifunctor L K T (.up ℤ) 1 1 2 rfl) := by
  rw [ι_totalSwap (.up ℤ) β K L 1 1 2 rfl rfl]
  exact neg_one_smul ℤ _

example : ιMapBifunctor K L T (.up ℤ) (-1) (-3) (-4) rfl ≫ (totalSwap (.up ℤ) β K L).f (-4) =
    -((β.app (K.X (-1))).app (L.X (-3)) ≫ ιMapBifunctor L K T (.up ℤ) (-3) (-1) (-4) rfl) := by
  rw [ι_totalSwap (.up ℤ) β K L (-1) (-3) (-4) rfl rfl]
  exact neg_one_smul ℤ _

example : ιMapBifunctor K L T (.up ℤ) 1 2 3 rfl ≫ (totalSwap (.up ℤ) β K L).f 3 =
    (β.app (K.X 1)).app (L.X 2) ≫ ιMapBifunctor L K T (.up ℤ) 2 1 3 rfl := by
  rw [ι_totalSwap (.up ℤ) β K L 1 2 3 rfl rfl]
  exact one_smul ℤ _
