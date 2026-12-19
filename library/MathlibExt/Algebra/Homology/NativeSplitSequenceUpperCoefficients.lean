/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexDegreeSplittingShortExact
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Original upper-triangular coefficients of native split rows

The original row is the native binary-biproduct split row. Its
upper-triangular middle map retains both original endpoint maps and
the actual off-diagonal coefficient. Composition keeps the original
noncommutative order. Native splitting maps retain exactness under
an arbitrary additive coefficient, with no global exactness premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  (X Y : C) [HasBinaryBiproducts C]

/-- The original split row is the native binary-biproduct inclusion and projection. -/
abbrev upperSplitRow : ShortComplex C :=
  ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) (biprod.snd : X ⊞ Y ⟶ Y) (by simp)

/-- The original binary-biproduct splitting is the native splitting alias. -/
abbrev upperSplitRowSplitting : (upperSplitRow X Y).Splitting :=
  Splitting.ofHasBinaryBiproduct X Y

/-- The original upper middle coefficient reuses the native four-component matrix map. -/
abbrev upperMiddleCoefficient (a : X ⟶ X) (b : Y ⟶ Y) (u : Y ⟶ X) :
    X ⊞ Y ⟶ X ⊞ Y :=
  Biprod.ofComponents a 0 u b

/-- The original first inclusion retains its endpoint coefficient under the upper middle map. -/
theorem inl_upperMiddleCoefficient (a : X ⟶ X) (b : Y ⟶ Y) (u : Y ⟶ X) :
    biprod.inl ≫ upperMiddleCoefficient X Y a b u = a ≫ biprod.inl := by
  simp only [upperMiddleCoefficient, Biprod.inl_ofComponents,
    Category.zero_comp, add_zero]

/-- The original second projection retains its endpoint coefficient under the upper middle map. -/
theorem upperMiddleCoefficient_snd (a : X ⟶ X) (b : Y ⟶ Y) (u : Y ⟶ X) :
    upperMiddleCoefficient X Y a b u ≫ biprod.snd = b ≫ biprod.snd := by
  simp only [upperMiddleCoefficient, Biprod.ofComponents_snd,
    Category.comp_zero, zero_add]

/-- Original endpoint and upper coefficients give the actual native map of the split row. -/
def upperSplitRowMap (a : X ⟶ X) (b : Y ⟶ Y) (u : Y ⟶ X) :
    upperSplitRow X Y ⟶ upperSplitRow X Y :=
  homMk a (upperMiddleCoefficient X Y a b u) b
    (inl_upperMiddleCoefficient X Y a b u).symm
    (upperMiddleCoefficient_snd X Y a b u)

/-- Actual native upper row maps retain the endpoint and off-diagonal composition law. -/
theorem upperSplitRowMap_comp
    (a a' : X ⟶ X) (b b' : Y ⟶ Y) (u u' : Y ⟶ X) :
    upperSplitRowMap X Y a b u ≫ upperSplitRowMap X Y a' b' u' =
      upperSplitRowMap X Y (a ≫ a') (b ≫ b') (u ≫ a' + b ≫ u') := by
  apply Hom.ext
  · rfl
  · simp only [upperSplitRowMap, upperMiddleCoefficient, Hom.comp,
      Biprod.ofComponents_comp, Category.comp_zero, Category.zero_comp,
      add_zero, zero_add]
  · rfl

/-- The original split row is short exact by its actual native splitting. -/
theorem upperSplitRow_shortExact : (upperSplitRow X Y).ShortExact :=
  (upperSplitRowSplitting X Y).shortExact

variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  (H : C ⥤ D) [H.Additive]

/-- The mapped original native splitting is an alias of its additive image. -/
abbrev mappedUpperSplitRowSplitting : ((upperSplitRow X Y).map H).Splitting :=
  (upperSplitRowSplitting X Y).map H

/-- Actual additive mapping retains original split-row short exactness. -/
theorem mappedUpperSplitRow_shortExact : ((upperSplitRow X Y).map H).ShortExact :=
  (mappedUpperSplitRowSplitting X Y H).shortExact

/-- Actual additive mapping retains the original upper middle coefficient and off-diagonal order. -/
theorem map_upperMiddleCoefficient (a : X ⟶ X) (b : Y ⟶ Y) (u : Y ⟶ X) :
    H.map (upperMiddleCoefficient X Y a b u) =
      H.map (biprod.fst ≫ a ≫ biprod.inl) +
        H.map (biprod.snd ≫ u ≫ biprod.inl) +
        H.map (biprod.snd ≫ b ≫ biprod.inr) := by
  simp only [upperMiddleCoefficient, Biprod.ofComponents, Category.comp_zero,
    Category.zero_comp, add_zero, H.map_add]

end CategoryTheory.ShortComplex
