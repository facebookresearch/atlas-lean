/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteCohomologicalWindowIntervals

/-!
# Coherence of finite-window interval transport

Native lower projections and upper inclusions respect identity and
composition, and changing the two endpoints gives a commutative square.
Any two valid windows are also canonically isomorphic through their
actual comparisons with Hⁿ(TK). These isomorphisms compose and retain
derived input morphisms; no common direction of interval inclusion is
assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC wC uD vD wD

namespace DerivedCategory.FiniteWindow

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (T : DerivedCategory C ⥤ DerivedCategory D) (n : ℤ) (K : DerivedCategory C)

@[simp]
theorem lowerIntervalMap_refl (a b : ℤ) : lowerIntervalMap T n a a b le_rfl K = 𝟙 _ := by
  simp [lowerIntervalMap, TStructure.t.natTransTruncGEOfLE_refl_app]

theorem lowerIntervalMap_trans (a₀ a₁ a₂ b : ℤ) (h₀₁ : a₀ ≤ a₁) (h₁₂ : a₁ ≤ a₂) :
    lowerIntervalMap T n a₀ a₁ b h₀₁ K ≫ lowerIntervalMap T n a₁ a₂ b h₁₂ K =
      lowerIntervalMap T n a₀ a₂ b (h₀₁.trans h₁₂) K := by
  rw [lowerIntervalMap, lowerIntervalMap, lowerIntervalMap, ← Functor.map_comp,
    ← T.map_comp, ← Functor.map_comp, TStructure.t.natTransTruncGEOfLE_trans_app]

@[simp]
theorem upperIntervalMap_refl (a b : ℤ) : upperIntervalMap T n a b b le_rfl K = 𝟙 _ := by
  simp [upperIntervalMap, TStructure.t.natTransTruncLEOfLE_refl_app]

theorem upperIntervalMap_trans (a b₀ b₁ b₂ : ℤ) (h₀₁ : b₀ ≤ b₁) (h₁₂ : b₁ ≤ b₂) :
    upperIntervalMap T n a b₀ b₁ h₀₁ K ≫ upperIntervalMap T n a b₁ b₂ h₁₂ K =
      upperIntervalMap T n a b₀ b₂ (h₀₁.trans h₁₂) K := by
  rw [upperIntervalMap, upperIntervalMap, upperIntervalMap, ← Functor.map_comp,
    ← T.map_comp, TStructure.t.natTransTruncLEOfLE_trans_app]

/-- Moving the lower and upper endpoints in either order gives the same native map. -/
theorem intervalRectangle (a₀ a₁ b₀ b₁ : ℤ) (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) :
    lowerIntervalMap T n a₀ a₁ b₀ ha K ≫ upperIntervalMap T n a₁ b₀ b₁ hb K =
      upperIntervalMap T n a₀ b₀ b₁ hb K ≫ lowerIntervalMap T n a₀ a₁ b₁ ha K := by
  rw [lowerIntervalMap, upperIntervalMap, lowerIntervalMap, upperIntervalMap,
    ← Functor.map_comp, ← T.map_comp, (TStructure.t.natTransTruncLEOfLE b₀ b₁ hb).naturality,
    T.map_comp, Functor.map_comp]

variable [T.CommShift ℤ] [T.IsTriangulated] (e d : ℤ) [StructuralAmplitude T e d]
  (a₀ b₀ a₁ b₁ : ℤ) (ha₀ : a₀ + d ≤ n) (hb₀ : n ≤ b₀ + e)
  (ha₁ : a₁ + d ≤ n) (hb₁ : n ≤ b₁ + e)

/-- Any two valid intervals are identified through the same actual input cohomology. -/
def betweenIso : (homologyFunctor D n).obj (T.obj ((window a₀ b₀).obj K)) ≅
    (homologyFunctor D n).obj (T.obj ((window a₁ b₁).obj K)) :=
  (comparisonIso T e d n a₀ b₀ ha₀ hb₀ K).symm ≪≫
    comparisonIso T e d n a₁ b₁ ha₁ hb₁ K

@[reassoc]
theorem betweenIso_factor : (comparisonIso T e d n a₀ b₀ ha₀ hb₀ K).hom ≫
    (betweenIso T n K e d a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁).hom =
      (comparisonIso T e d n a₁ b₁ ha₁ hb₁ K).hom := by
  simp only [betweenIso, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

/-- The interval identifications compose by cancellation of the actual intermediate comparison. -/
theorem betweenIso_trans (a₂ b₂ : ℤ) (ha₂ : a₂ + d ≤ n) (hb₂ : n ≤ b₂ + e) :
    (betweenIso T n K e d a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁).hom ≫
        (betweenIso T n K e d a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂).hom =
      (betweenIso T n K e d a₀ b₀ a₂ b₂ ha₀ hb₀ ha₂ hb₂).hom := by
  apply (cancel_epi (comparisonIso T e d n a₀ b₀ ha₀ hb₀ K).hom).mp
  rw [← Category.assoc, betweenIso_factor, betweenIso_factor, betweenIso_factor]

/-- Arbitrary derived input morphisms retain the actual interval-to-interval identification. -/
@[reassoc]
theorem betweenIso_naturality {L : DerivedCategory C} (f : K ⟶ L) :
    (homologyFunctor D n).map (T.map ((window a₀ b₀).map f)) ≫
        (betweenIso T n L e d a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁).hom =
      (betweenIso T n K e d a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁).hom ≫
        (homologyFunctor D n).map (T.map ((window a₁ b₁).map f)) := by
  apply (cancel_epi (comparisonIso T e d n a₀ b₀ ha₀ hb₀ K).hom).mp
  rw [← Category.assoc, ← comparisonIso_naturality, Category.assoc, betweenIso_factor,
    ← Category.assoc, betweenIso_factor, comparisonIso_naturality]

end DerivedCategory.FiniteWindow
