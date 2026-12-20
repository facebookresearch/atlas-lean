/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRows.Coefficients
public import MathlibExt.Algebra.Homology.SplitCycleRows.ChartNaturality

/-!
# Additive coefficient functors preserve the computed split kernels and cokernels

The native binary-biproduct comparison and actual boundary charts construct
the comparison isomorphisms. Their inclusion and quotient readers are the
original functor images. Naturality holds for every coefficient transformation,
using the actual split quotient to justify cancellation, without a flatness premise.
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
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The actual native split kernel is transported through the coefficient biproduct comparison. -/
def coefficientProjectionKernelIso (F : C ⥤ D) [F.Additive] (i : ι) :
    F.obj (kernel (R.homologyProjection.f i)) ≅
      kernel ((R.mapCoefficient F).homologyProjection.f i) :=
  (F.mapIso (R.projectionKernelIso i)).symm ≪≫
    F.mapBiprod (R.B i) (R.B (e i)) ≪≫ (R.mapCoefficient F).projectionKernelIso i

/-- The constructed coefficient-kernel chart preserves the actual kernel inclusion. -/
@[reassoc]
lemma coefficientProjectionKernelIso_hom_ι (F : C ⥤ D) [F.Additive] (i : ι) :
    (R.coefficientProjectionKernelIso F i).hom ≫
        kernel.ι ((R.mapCoefficient F).homologyProjection.f i) =
      F.map (kernel.ι (R.homologyProjection.f i)) := by
  calc
    _ = F.map ((R.projectionKernelIso i).inv) ≫
        (F.mapBiprod (R.B i) (R.B (e i))).hom ≫ (R.mapCoefficient F).complementInclusion i := by
      simp only [coefficientProjectionKernelIso, Iso.trans_hom, Iso.symm_hom,
        Functor.mapIso_inv, Category.assoc, (R.mapCoefficient F).projectionKernelIso_hom_ι]
    _ = F.map ((R.projectionKernelIso i).inv) ≫ F.map (R.complementInclusion i) := by
      rw [R.mapBiprod_hom_complementInclusion]
    _ = F.map ((R.projectionKernelIso i).inv ≫ R.complementInclusion i) := by
      rw [F.map_comp]
    _ = F.map (kernel.ι (R.homologyProjection.f i)) := by
      rw [R.projectionKernelIso_inv_complementInclusion]

/-- The actual native split cokernel is transported through the same boundary biproduct. -/
def coefficientSectionCokernelIso (F : C ⥤ D) [F.Additive] (i : ι) :
    F.obj (cokernel (R.homologySection.f i)) ≅
      cokernel ((R.mapCoefficient F).homologySection.f i) :=
  (F.mapIso (R.sectionCokernelIso i)).symm ≪≫
    F.mapBiprod (R.B i) (R.B (e i)) ≪≫ (R.mapCoefficient F).sectionCokernelIso i

/-- The constructed coefficient-cokernel chart preserves the original native quotient map. -/
@[reassoc]
lemma coefficientSectionCokernelIso_π_hom (F : C ⥤ D) [F.Additive] (i : ι) :
    F.map (cokernel.π (R.homologySection.f i)) ≫
        (R.coefficientSectionCokernelIso F i).hom =
      cokernel.π ((R.mapCoefficient F).homologySection.f i) := by
  calc
    _ = F.map (cokernel.π (R.homologySection.f i)) ≫
        F.map ((R.sectionCokernelIso i).inv) ≫
        (F.mapBiprod (R.B i) (R.B (e i))).hom ≫ ((R.mapCoefficient F).sectionCokernelIso i).hom := by
      simp only [coefficientSectionCokernelIso, Iso.trans_hom, Iso.symm_hom,
        Functor.mapIso_inv, Category.assoc]
    _ = F.map (R.complementProjection i) ≫
        (F.mapBiprod (R.B i) (R.B (e i))).hom ≫ ((R.mapCoefficient F).sectionCokernelIso i).hom := by
      rw [← Category.assoc, ← F.map_comp, R.sectionCokernelIso_π_inv, Category.assoc]
    _ = (R.mapCoefficient F).complementProjection i ≫ ((R.mapCoefficient F).sectionCokernelIso i).hom := by
      rw [← Category.assoc, R.map_complementProjection_mapBiprod_hom]
    _ = cokernel.π ((R.mapCoefficient F).homologySection.f i) :=
      (R.mapCoefficient F).complementProjection_sectionCokernelIso_hom i

/-- The actual coefficient-kernel comparison is natural in every coefficient transformation. -/
lemma coefficientProjectionKernelIso_naturality (η : F ⟶ G) (i : ι) :
    (R.coefficientProjectionKernelIso F i).hom ≫
        (R.coefficientMorphism η).projectionKernelMap i =
      η.app (kernel (R.homologyProjection.f i)) ≫
        (R.coefficientProjectionKernelIso G i).hom := by
  apply (cancel_mono (kernel.ι ((R.mapCoefficient G).homologyProjection.f i))).1
  simp only [Category.assoc, (R.coefficientMorphism η).projectionKernelMap_ι,
    R.coefficientProjectionKernelIso_hom_ι_assoc, R.coefficientProjectionKernelIso_hom_ι]
  exact η.naturality (kernel.ι (R.homologyProjection.f i))

/-- The actual split-cokernel comparison is natural without requiring preservation of all epis. -/
lemma coefficientSectionCokernelIso_naturality (η : F ⟶ G) (i : ι) :
    (R.coefficientSectionCokernelIso F i).hom ≫
        (R.coefficientMorphism η).sectionCokernelMap i =
      η.app (cokernel (R.homologySection.f i)) ≫
        (R.coefficientSectionCokernelIso G i).hom := by
  let s : SplitEpi (cokernel.π (R.homologySection.f i)) :=
    ⟨R.cokernelQuotientSection i, R.cokernelQuotientSection_π i⟩
  letI : IsSplitEpi (cokernel.π (R.homologySection.f i)) := ⟨⟨s⟩⟩
  haveI : IsSplitEpi (F.map (cokernel.π (R.homologySection.f i))) := inferInstance
  apply (cancel_epi (F.map (cokernel.π (R.homologySection.f i)))).1
  rw [← Category.assoc, R.coefficientSectionCokernelIso_π_hom,
    (R.coefficientMorphism η).π_sectionCokernelMap]
  rw [η.naturality_assoc, R.coefficientSectionCokernelIso_π_hom]

end HomologicalComplex.SplitCycleRows
