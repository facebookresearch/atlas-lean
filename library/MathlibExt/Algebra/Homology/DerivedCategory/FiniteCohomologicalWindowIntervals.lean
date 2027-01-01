/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteCohomologicalWindowNaturality

/-!
# Transport between valid finite intervals

Raising the lower endpoint uses the native lower-truncation projection;
raising the upper endpoint uses the native upper-truncation inclusion.
For intervals satisfying the structural bounds, their images on Hⁿ are
isomorphisms and agree with the actual window comparisons. This retains
the two different directions rather than inventing a map for every
inclusion of intervals.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC wC uD vD wD

namespace DerivedCategory.FiniteWindow

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (T : DerivedCategory C ⥤ DerivedCategory D) (n a₀ a₁ b : ℤ) (h : a₀ ≤ a₁)
  (K : DerivedCategory C)

/-- Raise the lower endpoint using the actual native truncation projection. -/
def lowerIntervalMap : (homologyFunctor D n).obj (T.obj ((window a₀ b).obj K)) ⟶
    (homologyFunctor D n).obj (T.obj ((window a₁ b).obj K)) :=
  (homologyFunctor D n).map (T.map ((TStructure.t.truncLE b).map
    ((TStructure.t.natTransTruncGEOfLE a₀ a₁ h).app K)))

@[reassoc]
theorem lowerIntervalMap_upper : lowerIntervalMap T n a₀ a₁ b h K ≫ upperMap T n a₁ b K =
    upperMap T n a₀ b K ≫ (homologyFunctor D n).map
      (T.map ((TStructure.t.natTransTruncGEOfLE a₀ a₁ h).app K)) := by
  rw [lowerIntervalMap, upperMap, upperMap, ← Functor.map_comp, ← T.map_comp,
    (TStructure.t.truncLEι b).naturality, T.map_comp, Functor.map_comp, Functor.id_map]

@[reassoc]
theorem lowerMap_interval : lowerMap T n a₀ K ≫ (homologyFunctor D n).map
    (T.map ((TStructure.t.natTransTruncGEOfLE a₀ a₁ h).app K)) = lowerMap T n a₁ K := by
  rw [lowerMap, lowerMap, ← Functor.map_comp, ← T.map_comp,
    TStructure.t.π_natTransTruncGEOfLE_app]

variable [T.CommShift ℤ] [T.IsTriangulated] (e d : ℤ) [hAmplitude : StructuralAmplitude T e d]
  (ha₀ : a₀ + d ≤ n) (ha₁ : a₁ + d ≤ n) (hb : n ≤ b + e)

/-- The actual lower-interval map transports the two canonical comparisons. -/
theorem comparisonIso_lower_interval :
    (comparisonIso T e d n a₀ b ha₀ hb K).hom ≫ lowerIntervalMap T n a₀ a₁ b h K =
      (comparisonIso T e d n a₁ b ha₁ hb K).hom := by
  letI := upperMap_isIso T e d n a₁ b K hb
  apply (cancel_mono (upperMap T n a₁ b K)).mp
  rw [Category.assoc, lowerIntervalMap_upper, ← Category.assoc,
    comparisonIso_cospan, lowerMap_interval, comparisonIso_cospan]

include hAmplitude ha₀ ha₁ hb in
/-- Invertibility follows from the proved comparison equation, not an input law. -/
theorem lowerIntervalMap_isIso : IsIso (lowerIntervalMap T n a₀ a₁ b h K) :=
  IsIso.of_isIso_fac_left (comparisonIso_lower_interval T n a₀ a₁ b h K e d ha₀ ha₁ hb)

end DerivedCategory.FiniteWindow

namespace DerivedCategory.FiniteWindow

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (T : DerivedCategory C ⥤ DerivedCategory D) (n a b₀ b₁ : ℤ) (h : b₀ ≤ b₁)
  (K : DerivedCategory C)

/-- Raise the upper endpoint using the actual native truncation inclusion. -/
def upperIntervalMap : (homologyFunctor D n).obj (T.obj ((window a b₀).obj K)) ⟶
    (homologyFunctor D n).obj (T.obj ((window a b₁).obj K)) :=
  (homologyFunctor D n).map (T.map ((TStructure.t.natTransTruncLEOfLE b₀ b₁ h).app
    ((TStructure.t.truncGE a).obj K)))

@[reassoc]
theorem upperIntervalMap_upper : upperIntervalMap T n a b₀ b₁ h K ≫ upperMap T n a b₁ K =
    upperMap T n a b₀ K := by
  rw [upperIntervalMap, upperMap, upperMap, ← Functor.map_comp, ← T.map_comp,
    TStructure.t.natTransTruncLEOfLE_ι_app]

variable [T.CommShift ℤ] [T.IsTriangulated] (e d : ℤ) [hAmplitude : StructuralAmplitude T e d]
  (ha : a + d ≤ n) (hb₀ : n ≤ b₀ + e) (hb₁ : n ≤ b₁ + e)

/-- The actual upper-interval map transports the two canonical comparisons. -/
theorem comparisonIso_upper_interval :
    (comparisonIso T e d n a b₀ ha hb₀ K).hom ≫ upperIntervalMap T n a b₀ b₁ h K =
      (comparisonIso T e d n a b₁ ha hb₁ K).hom := by
  letI := upperMap_isIso T e d n a b₁ K hb₁
  apply (cancel_mono (upperMap T n a b₁ K)).mp
  rw [Category.assoc, upperIntervalMap_upper, comparisonIso_cospan, comparisonIso_cospan]

include hAmplitude ha hb₀ hb₁ in
theorem upperIntervalMap_isIso : IsIso (upperIntervalMap T n a b₀ b₁ h K) :=
  IsIso.of_isIso_fac_left (comparisonIso_upper_interval T n a b₀ b₁ h K e d ha hb₀ hb₁)

end DerivedCategory.FiniteWindow
