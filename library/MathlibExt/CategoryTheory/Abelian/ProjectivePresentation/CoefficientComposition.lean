/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.CoefficientNaturality
public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.KernelComparisonHomology

/-!
# Actual comparison under composition of presentation coefficients

The existing native kernel comparison maps the image of a first coefficient
defect to the defect of the composite coefficient. Its component is the
general homology comparison on the actual zero-incoming mapped-inclusion
complex, transported through the original kernel charts. Naturality and
composition use actual presentation lifts and native kernel inclusions;
no preservation of the defect kernel is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD uE vE uH vH

namespace CategoryTheory.ProjectivePresentation

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (P : ∀ X : C, ProjectivePresentation X)
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]

/-- The native kernel comparison supplies the actual composite-coefficient defect comparison. -/
def coefficientDefectComposition :
    coefficientDefectFunctor P F ⋙ G ⟶ coefficientDefectFunctor P (F ⋙ G) where
  app X := kernelComparison (F.map (kernel.ι (P X).f)) G
  naturality {X Y} f := by
    apply (cancel_mono (kernel.ι (G.map (F.map (kernel.ι (P Y).f))))).mp
    simp only [Functor.comp_map, Category.assoc, kernelComparison_comp_ι,
      coefficientDefectFunctor_map, leftDefectMap_inclusion,
      leftDefectMap_inclusion_assoc]
    rw [← Functor.map_comp, leftDefectMap_inclusion, Functor.map_comp]

/-- Every comparison component is the existing native kernel comparison of the mapped inclusion. -/
@[simp]
lemma coefficientDefectComposition_app (X : C) :
    (coefficientDefectComposition P F G).app X =
      kernelComparison (F.map (kernel.ι (P X).f)) G := rfl

/-- The comparison retains the actual image of the first defect-kernel inclusion. -/
@[reassoc (attr := simp)]
lemma coefficientDefectComposition_inclusion (X : C) :
    (coefficientDefectComposition P F G).app X ≫
      kernel.ι (G.map (F.map (kernel.ι (P X).f))) =
        G.map (kernel.ι (F.map (kernel.ι (P X).f))) :=
  kernelComparison_comp_ι _ _

/-- The same component is the general homology comparison through actual zero-incoming charts. -/
lemma coefficientDefectComposition_generalHomology (X : C) :
    G.map (ShortComplex.homologyKernelIsoOfZeroF
        (ShortComplex.zeroIncomingComplex (F.map (kernel.ι (P X).f))) rfl).inv ≫
      ShortComplex.homologyCokernelComparison
        (ShortComplex.zeroIncomingComplex (F.map (kernel.ι (P X).f))) G ≫
      (ShortComplex.zeroIncomingMappedHomologyKernelIso (F.map (kernel.ι (P X).f)) G).hom =
        (coefficientDefectComposition P F G).app X :=
  ShortComplex.kernelComparison_eq_transported_homologyCokernelComparison _ _

variable {H : Type uH} [Category.{vH} H] [Abelian H]
  (K : E ⥤ H) [K.Additive]

/-- Three coefficient stages have the actual native kernel-comparison composition law. -/
@[reassoc]
lemma coefficientDefectComposition_three (X : C) :
    K.map ((coefficientDefectComposition P F G).app X) ≫
      (coefficientDefectComposition P (F ⋙ G) K).app X =
        (coefficientDefectComposition P F (G ⋙ K)).app X := by
  apply (cancel_mono (kernel.ι (K.map (G.map (F.map (kernel.ι (P X).f)))))).mp
  rw [Category.assoc, coefficientDefectComposition_inclusion,
    ← Functor.map_comp, coefficientDefectComposition_inclusion,
    coefficientDefectComposition_inclusion]
  all_goals rfl

variable (G' : D ⥤ E) [G'.Additive] (τ : G ⟶ G')

/-- A transformation of the second coefficient commutes with the actual composite comparison. -/
@[reassoc]
lemma coefficientDefectComposition_second_naturality (X : C) :
    (coefficientDefectComposition P F G).app X ≫
      (coefficientDefectNatTrans (F ⋙ G) (F ⋙ G') (whiskerLeft F τ) P).app X =
        τ.app ((coefficientDefectFunctor P F).obj X) ≫
          (coefficientDefectComposition P F G').app X := by
  apply (cancel_mono (kernel.ι (G'.map (F.map (kernel.ι (P X).f))))).mp
  simp only [Category.assoc, coefficientDefectNatTrans_app,
    leftDefectCoefficientMap_inclusion, coefficientDefectComposition_inclusion,
    coefficientDefectComposition_inclusion_assoc, whiskerLeft_app]
  exact τ.naturality (kernel.ι (F.map (kernel.ι (P X).f)))

variable (F' : C ⥤ D) [F'.Additive] (σ : F ⟶ F')

/-- A transformation of the first coefficient commutes with the same actual composite comparison. -/
@[reassoc]
lemma coefficientDefectComposition_first_naturality (X : C) :
    G.map ((coefficientDefectNatTrans F F' σ P).app X) ≫
      (coefficientDefectComposition P F' G).app X =
        (coefficientDefectComposition P F G).app X ≫
          (coefficientDefectNatTrans (F ⋙ G) (F' ⋙ G) (whiskerRight σ G) P).app X := by
  apply (cancel_mono (kernel.ι (G.map (F'.map (kernel.ι (P X).f))))).mp
  simp only [Category.assoc, coefficientDefectNatTrans_app,
    coefficientDefectComposition_inclusion, leftDefectCoefficientMap_inclusion,
    leftDefectCoefficientMap_inclusion_assoc, whiskerRight_app]
  rw [← Functor.map_comp, leftDefectCoefficientMap_inclusion, Functor.map_comp]

end CategoryTheory.ProjectivePresentation
