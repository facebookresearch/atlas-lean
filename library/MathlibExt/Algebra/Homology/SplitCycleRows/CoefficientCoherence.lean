/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRows.FunctorCharts
public import MathlibExt.Algebra.Homology.SplitCycleRows.Contraction

/-!
# Identity and composition of coefficient actions on the computed charts

The native kernel and cokernel maps compose in the same order as the
coefficient transformations. The boundary coordinate maps and actual
contraction squares give the same composition, including when either
coefficient component is noninvertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v u' v' w

namespace HomologicalComplex.SplitCycleRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c}
  {e : ι ≃ ι} (R : SplitCycleRows K e)
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

/-- The identity coefficient transformation acts as the identity on the actual split kernel. -/
lemma coefficientProjectionKernelMap_id :
    (R.coefficientMorphism (𝟙 F)).projectionKernelMap =
      fun i => 𝟙 (kernel ((R.mapCoefficient F).homologyProjection.f i)) := by
  funext i
  apply (cancel_mono (kernel.ι ((R.mapCoefficient F).homologyProjection.f i))).1
  simp only [Morphism.projectionKernelMap_ι, coefficientMorphism,
    NatTrans.id_app, Category.id_comp, Category.comp_id]

/-- Native kernel maps respect composition of arbitrary coefficient transformations. -/
lemma coefficientProjectionKernelMap_comp (η : F ⟶ G) (θ : G ⟶ H) (i : ι) :
    (R.coefficientMorphism (η ≫ θ)).projectionKernelMap i =
      (R.coefficientMorphism η).projectionKernelMap i ≫
        (R.coefficientMorphism θ).projectionKernelMap i := by
  apply (cancel_mono (kernel.ι ((R.mapCoefficient H).homologyProjection.f i))).1
  simp only [Category.assoc, Morphism.projectionKernelMap_ι,
    Morphism.projectionKernelMap_ι_assoc, coefficientMorphism, NatTrans.comp_app]

/-- The identity coefficient transformation acts as the identity on the actual split cokernel. -/
lemma coefficientSectionCokernelMap_id :
    (R.coefficientMorphism (𝟙 F)).sectionCokernelMap =
      fun i => 𝟙 (cokernel ((R.mapCoefficient F).homologySection.f i)) := by
  funext i
  apply (cancel_epi (cokernel.π ((R.mapCoefficient F).homologySection.f i))).1
  simp only [Morphism.π_sectionCokernelMap, coefficientMorphism,
    NatTrans.id_app, Category.id_comp, Category.comp_id]

/-- Native cokernel maps respect the same coefficient composition order. -/
lemma coefficientSectionCokernelMap_comp (η : F ⟶ G) (θ : G ⟶ H) (i : ι) :
    (R.coefficientMorphism (η ≫ θ)).sectionCokernelMap i =
      (R.coefficientMorphism η).sectionCokernelMap i ≫
        (R.coefficientMorphism θ).sectionCokernelMap i := by
  apply (cancel_epi (cokernel.π ((R.mapCoefficient F).homologySection.f i))).1
  simp only [Category.assoc, Morphism.π_sectionCokernelMap,
    Morphism.π_sectionCokernelMap_assoc, coefficientMorphism, NatTrans.comp_app]

/-- Boundary-coordinate maps have the same composition as the native kernel and cokernel maps. -/
lemma coefficientComplementMap_comp (η : F ⟶ G) (θ : G ⟶ H) (i : ι) :
    (R.coefficientMorphism (η ≫ θ)).complementMap i =
      (R.coefficientMorphism η).complementMap i ≫
        (R.coefficientMorphism θ).complementMap i := by
  simp only [Morphism.complementMap, coefficientMorphism, NatTrans.comp_app,
    biprod.map_comp]

/-- The actual native homology maps preserve coefficient composition in the original order. -/
lemma coefficientHomologyMap_comp (η : F ⟶ G) (θ : G ⟶ H) (i : ι) :
    homologyMap (((η ≫ θ).mapHomologicalComplex c).app K) i =
      homologyMap ((η.mapHomologicalComplex c).app K) i ≫
        homologyMap ((θ.mapHomologicalComplex c).app K) i := by
  rw [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app, homologyMap_comp]

/-- Two coefficient changes paste the actual boundary-contraction squares without inverses. -/
lemma coefficient_contraction_comp (η : F ⟶ G) (θ : G ⟶ H) (i j : ι) :
    (R.mapCoefficient F).contractibleEndomorphismHomotopy.hom i j ≫ η.app (K.X j) ≫
        θ.app (K.X j) =
      η.app (K.X i) ≫ θ.app (K.X i) ≫
        (R.mapCoefficient H).contractibleEndomorphismHomotopy.hom i j := by
  rw [← Category.assoc, R.coefficient_contraction_naturality η,
    Category.assoc, R.coefficient_contraction_naturality θ]

end HomologicalComplex.SplitCycleRows
