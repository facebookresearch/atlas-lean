/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideFamilyComparisonRows
public import MathlibExt.Algebra.Homology.WideJointKernelCoefficientMaps

/-!
# Original coefficients act on the actual kernel comparison rows

The common-source coefficient, independent target coefficients and the
original wide-kernel coefficient map give an actual native short-complex
morphism. Its squares, identities and composition retain every original
coefficient and mapped equation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X X' : C} {Y Y' : I → C}
  (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  (g : ∀ i, X' ⟶ Y' i) (L : ∀ i, KernelFork (g i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasWidePullback X' (fun i => (L i).pt) (fun i => (L i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => F.obj (Y' i))]

/-- Original compatible coefficient squares give the actual native kernel-row morphism. -/
def wideKernelComparisonRowMap (hL : ∀ i, IsLimit (L i))
    (p : X ⟶ X') (q : ∀ i, Y i ⟶ Y' i) (w : ∀ i, f i ≫ q i = p ≫ g i) :
    wideKernelComparisonRow F f K ⟶ wideKernelComparisonRow F g L where
  τ₁ := F.map (wideJointKernelMap f K g L hL p q w)
  τ₂ := F.map p
  τ₃ := Pi.map (fun i => F.map (q i))
  comm₁₂ := by
    change F.map (wideJointKernelMap f K g L hL p q w) ≫ F.map (wideJointKernelι g L) =
      F.map (wideJointKernelι f K) ≫ F.map p
    rw [← F.map_comp, wideJointKernelMap_ι, F.map_comp]
  comm₂₃ := by
    exact (familyProduct_coefficient_square _ _ _ _
      (by intro i; rw [← F.map_comp, ← F.map_comp, w i])).symm

/-- The native kernel-row map retains the actual mapped common-source coefficient. -/
theorem wideKernelComparisonRowMap_τ₂ (hL : ∀ i, IsLimit (L i))
    (p : X ⟶ X') (q : ∀ i, Y i ⟶ Y' i) (w : ∀ i, f i ≫ q i = p ≫ g i) :
    (wideKernelComparisonRowMap F f K g L hL p q w).τ₂ = F.map p := rfl

/-- The native row's first map retains the original joint coefficient transport. -/
theorem wideKernelComparisonRowMap_τ₁ (hL : ∀ i, IsLimit (L i))
    (p : X ⟶ X') (q : ∀ i, Y i ⟶ Y' i) (w : ∀ i, f i ≫ q i = p ≫ g i) :
    (wideKernelComparisonRowMap F f K g L hL p q w).τ₁ =
      F.map (wideJointKernelMap f K g L hL p q w) := rfl

/-- Original identity coefficients give the actual native identity comparison-row map. -/
theorem wideKernelComparisonRowMap_id (hK : ∀ i, IsLimit (K i)) :
    wideKernelComparisonRowMap F f K f K hK (𝟙 X) (fun i => 𝟙 (Y i))
      (by intro i; rw [Category.comp_id, Category.id_comp]) = 𝟙 _ := by
  apply ShortComplex.hom_ext
  · change F.map (wideJointKernelMap f K f K hK (𝟙 X) _ _) = 𝟙 _
    rw [wideJointKernelMap_id, F.map_id]
  · exact F.map_id _
  · change Pi.map (fun i => F.map (𝟙 (Y i))) = 𝟙 _
    simp only [F.map_id, Pi.map_id]

section Composition

variable {X'' : C} {Y'' : I → C} (h : ∀ i, X'' ⟶ Y'' i)
  (M : ∀ i, KernelFork (h i))
  [HasWidePullback X'' (fun i => (M i).pt) (fun i => (M i).ι)]
  [HasProduct (fun i => F.obj (Y'' i))]

/-- Actual kernel comparison rows retain original independent coefficient composition. -/
theorem wideKernelComparisonRowMap_comp (hL : ∀ i, IsLimit (L i))
    (hM : ∀ i, IsLimit (M i)) (p : X ⟶ X') (p' : X' ⟶ X'')
    (q : ∀ i, Y i ⟶ Y' i) (q' : ∀ i, Y' i ⟶ Y'' i)
    (w : ∀ i, f i ≫ q i = p ≫ g i) (w' : ∀ i, g i ≫ q' i = p' ≫ h i) :
    wideKernelComparisonRowMap F f K g L hL p q w ≫
      wideKernelComparisonRowMap F g L h M hM p' q' w' =
        wideKernelComparisonRowMap F f K h M hM (p ≫ p') (fun i => q i ≫ q' i)
          (by intro i; rw [← Category.assoc, w i, Category.assoc, w' i, ← Category.assoc]) := by
  apply ShortComplex.hom_ext
  · change F.map (wideJointKernelMap f K g L hL p q w) ≫
      F.map (wideJointKernelMap g L h M hM p' q' w') = _
    rw [← F.map_comp, wideJointKernelMap_comp]
  · change F.map p ≫ F.map p' = F.map (p ≫ p')
    exact (F.map_comp _ _).symm
  · change Pi.map (fun i => F.map (q i)) ≫ Pi.map (fun i => F.map (q' i)) = _
    simp only [Pi.map_comp_map, F.map_comp]

end Composition

end CategoryTheory.Limits.JointEquations

