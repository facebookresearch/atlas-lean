/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingBiproduct
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Native splitting transport through a preserved binary biproduct

The mapped binary bicone supplies the decomposition identity for the mapped original
short complex. The retraction and section retain their actual functor images.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] {S : ShortComplex C}

/-- A bilimit for the actual mapped bicone transports the original native splitting. -/
@[simps]
def mapOfIsBinaryBilimit (s : S.Splitting) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hb : (F.mapBinaryBicone s.binaryBicone).IsBilimit) : (S.map F).Splitting where
  r := F.map s.r
  s := F.map s.s
  f_r := by
    change F.map S.f ≫ F.map s.r = 𝟙 (F.obj S.X₁)
    rw [← F.map_comp, s.f_r, F.map_id]
  s_g := by
    change F.map s.s ≫ F.map S.g = 𝟙 (F.obj S.X₃)
    rw [← F.map_comp, s.s_g, F.map_id]
  id := by
    change F.map s.r ≫ F.map S.f + F.map S.g ≫ F.map s.s = 𝟙 (F.obj S.X₂)
    exact IsBilimit.binary_total hb

/-- Preservation of the binary biproduct of the two end objects transports a native splitting. -/
@[simps! r s]
def mapOfPreservesBinaryBiproduct (s : S.Splitting) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesBinaryBiproduct S.X₁ S.X₃ F] :
    (S.map F).Splitting :=
  s.mapOfIsBinaryBilimit F (isBinaryBilimitOfPreserves F s.binaryBiconeIsBilimit)

/-- The transported native splitting retains the actual mapped binary bicone. -/
theorem mapOfIsBinaryBilimit_binaryBicone (s : S.Splitting) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] (hb : (F.mapBinaryBicone s.binaryBicone).IsBilimit) :
    (s.mapOfIsBinaryBilimit F hb).binaryBicone = F.mapBinaryBicone s.binaryBicone := rfl

end CategoryTheory.ShortComplex.Splitting
