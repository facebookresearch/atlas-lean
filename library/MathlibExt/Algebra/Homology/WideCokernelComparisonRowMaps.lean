/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideFamilyComparisonRows
public import MathlibExt.Algebra.Homology.WideJointCokernelCoefficientMaps

/-!
# Original coefficients act on the actual quotient comparison rows

Independent original image coefficients, the common-target coefficient and
the original joint quotient map form a native comparison-row morphism.
Its two original squares and functor laws retain the actual coproduct and
mapped projection directions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X X' : C} {Y Y' : I → C}
  (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  (g : ∀ i, Y' i ⟶ X') (S : ∀ i, CokernelCofork (g i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasWidePushout X' (fun i => (S i).pt) (fun i => (S i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => F.obj (Y' i))]

/-- Original compatible image coefficients give the actual native quotient comparison-row map. -/
def wideCokernelComparisonRowMap (hQ : ∀ i, IsColimit (Q i))
    (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X') (w : ∀ i, f i ≫ q = p i ≫ g i) :
    wideCokernelComparisonRow F f Q ⟶ wideCokernelComparisonRow F g S where
  τ₁ := Sigma.map (fun i => F.map (p i))
  τ₂ := F.map q
  τ₃ := F.map (wideJointCokernelMap f Q g S hQ p q w)
  comm₁₂ := by
    exact (familyCoproduct_coefficient_square _ _ _ _
      (by intro i; rw [← F.map_comp, ← F.map_comp, w i])).symm
  comm₂₃ := by
    change F.map q ≫ F.map (wideJointCokernelπ g S) =
      F.map (wideJointCokernelπ f Q) ≫ F.map (wideJointCokernelMap f Q g S hQ p q w)
    rw [← F.map_comp, ← F.map_comp, wideJointCokernelπ_map]

/-- The native quotient row retains its original mapped common-target coefficient. -/
theorem wideCokernelComparisonRowMap_τ₂ (hQ : ∀ i, IsColimit (Q i))
    (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X') (w : ∀ i, f i ≫ q = p i ≫ g i) :
    (wideCokernelComparisonRowMap F f Q g S hQ p q w).τ₂ = F.map q := rfl

/-- The native row retains the actual original joint-quotient coefficient map. -/
theorem wideCokernelComparisonRowMap_τ₃ (hQ : ∀ i, IsColimit (Q i))
    (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X') (w : ∀ i, f i ≫ q = p i ≫ g i) :
    (wideCokernelComparisonRowMap F f Q g S hQ p q w).τ₃ =
      F.map (wideJointCokernelMap f Q g S hQ p q w) := rfl

/-- Original identity coefficients give the actual native identity quotient-row map. -/
theorem wideCokernelComparisonRowMap_id (hQ : ∀ i, IsColimit (Q i)) :
    wideCokernelComparisonRowMap F f Q f Q hQ (fun i => 𝟙 (Y i)) (𝟙 X)
      (by intro i; rw [Category.comp_id, Category.id_comp]) = 𝟙 _ := by
  apply ShortComplex.hom_ext
  · change Sigma.map (fun i => F.map (𝟙 (Y i))) = 𝟙 _
    simp only [F.map_id, Sigma.map_id]
  · exact F.map_id _
  · change F.map (wideJointCokernelMap f Q f Q hQ _ (𝟙 X) _) = 𝟙 _
    rw [wideJointCokernelMap_id, F.map_id]

section Composition

variable {X'' : C} {Y'' : I → C} (h : ∀ i, Y'' i ⟶ X'')
  (T : ∀ i, CokernelCofork (h i))
  [HasWidePushout X'' (fun i => (T i).pt) (fun i => (T i).π)]
  [HasCoproduct (fun i => F.obj (Y'' i))]

/-- Actual quotient comparison rows retain independent original image-coefficient composition. -/
theorem wideCokernelComparisonRowMap_comp (hQ : ∀ i, IsColimit (Q i))
    (hS : ∀ i, IsColimit (S i)) (p : ∀ i, Y i ⟶ Y' i) (p' : ∀ i, Y' i ⟶ Y'' i)
    (q : X ⟶ X') (q' : X' ⟶ X'') (w : ∀ i, f i ≫ q = p i ≫ g i)
    (w' : ∀ i, g i ≫ q' = p' i ≫ h i) :
    wideCokernelComparisonRowMap F f Q g S hQ p q w ≫
      wideCokernelComparisonRowMap F g S h T hS p' q' w' =
        wideCokernelComparisonRowMap F f Q h T hQ (fun i => p i ≫ p' i) (q ≫ q')
          (by intro i; rw [← Category.assoc, w i, Category.assoc, w' i, ← Category.assoc]) := by
  apply ShortComplex.hom_ext
  · change Sigma.map (fun i => F.map (p i)) ≫ Sigma.map (fun i => F.map (p' i)) = _
    simp only [Sigma.map_comp_map, F.map_comp]
  · change F.map q ≫ F.map q' = F.map (q ≫ q')
    exact (F.map_comp _ _).symm
  · change F.map (wideJointCokernelMap f Q g S hQ p q w) ≫
      F.map (wideJointCokernelMap g S h T hS p' q' w') = _
    rw [← F.map_comp, wideJointCokernelMap_comp]

end Composition

end CategoryTheory.Limits.JointEquations

