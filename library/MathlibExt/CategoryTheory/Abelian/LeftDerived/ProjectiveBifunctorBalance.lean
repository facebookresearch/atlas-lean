/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ProjectiveBifunctorTotal
public import MathlibExt.CategoryTheory.Abelian.LeftDerivedBifunctor

/-!
# Balance of the two partial left derivations

The common projective total reads the first and second partial left
derivations through the original augmentation maps, actual single-column
charts, and native projective-resolution computing isomorphisms. Their
ratio is the balance comparison. Exactness is required only for partial
functors at projective resolution terms.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u₁ v₁ u₂ v₂ uE vE

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasProjectiveResolutions C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasProjectiveResolutions C₂]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C₁ ⥤ C₂ ⥤ E) [F.Additive] [∀ X : C₁, (F.obj X).Additive]
  [hF : ProjectivePartialExact F]
  {X : C₁} {Y : C₂}

include hF in
/-- First-variable derivation read from the original common total. -/
def projectiveBifunctorFirstDerivedReader
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ) :
    (projectiveResolutionBifunctorTotal F P Q).homology n ≅
      ((F.flip.obj Y).leftDerived n).obj X := by
  letI := projectiveResolutionBifunctorRightTotalAugmentation_quasiIso F P Q
  exact asIso (HomologicalComplex.homologyMap
    (projectiveResolutionBifunctorRightTotalAugmentation F P Q) n) ≪≫
      (HomologicalComplex.homologyMapIso
        (projectiveResolutionBifunctorRightSingleTotalIso F P Q) n).symm ≪≫
          (P.isoLeftDerivedObj (F.flip.obj Y) n).symm

include hF in
/-- Second-variable derivation read from the same original common total. -/
def projectiveBifunctorSecondDerivedReader
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ) :
    (projectiveResolutionBifunctorTotal F P Q).homology n ≅
      ((F.obj X).leftDerived n).obj Y := by
  letI := projectiveResolutionBifunctorLeftTotalAugmentation_quasiIso F P Q
  exact asIso (HomologicalComplex.homologyMap
    (projectiveResolutionBifunctorLeftTotalAugmentation F P Q) n) ≪≫
      (HomologicalComplex.homologyMapIso
        (projectiveResolutionBifunctorLeftSingleTotalIso F P Q) n).symm ≪≫
          (Q.isoLeftDerivedObj (F.obj X) n).symm

include hF in
/-- The first and second left derivations are compared by their actual
projective-resolution readers, without a supplied balance isomorphism. -/
def projectiveBifunctorLeftDerivedBalanceIso
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ) :
    ((F.flip.obj Y).leftDerived n).obj X ≅ ((F.obj X).leftDerived n).obj Y :=
  (projectiveBifunctorFirstDerivedReader F P Q n).symm ≪≫
    projectiveBifunctorSecondDerivedReader F P Q n

/-- The balance comparison retains the common-total computing readers. -/
@[reassoc]
theorem projectiveBifunctorLeftDerivedBalanceIso_reader
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ) :
    (projectiveBifunctorFirstDerivedReader F P Q n).hom ≫
      (projectiveBifunctorLeftDerivedBalanceIso F P Q n).hom =
        (projectiveBifunctorSecondDerivedReader F P Q n).hom := by
  dsimp only [projectiveBifunctorLeftDerivedBalanceIso, Iso.trans_hom, Iso.symm_hom]
  exact (projectiveBifunctorFirstDerivedReader F P Q n).hom_inv_id_assoc _

include hF in
/-- A projective first input is acyclic for derivation in the second
variable, by the earned balance and native projective-input vanishing. -/
theorem isZero_leftDerived_second_succ_of_projective_first
    (P : C₁) [Projective P] (Y : C₂) (n : ℕ) :
    IsZero (((F.obj P).leftDerived (n + 1)).obj Y) :=
  IsZero.of_iso (Functor.isZero_leftDerived_obj_projective_succ (F.flip.obj Y) n P)
    (projectiveBifunctorLeftDerivedBalanceIso F
      (projectiveResolution P) (projectiveResolution Y) (n + 1)).symm

include hF in
/-- A projective second input is acyclic for derivation in the first
variable under the same standard projective-partial exactness hypotheses. -/
theorem isZero_leftDerived_first_succ_of_projective_second
    (X : C₁) (Q : C₂) [Projective Q] (n : ℕ) :
    IsZero (((F.flip.obj Q).leftDerived (n + 1)).obj X) :=
  IsZero.of_iso (Functor.isZero_leftDerived_obj_projective_succ (F.obj X) n Q)
    (projectiveBifunctorLeftDerivedBalanceIso F
      (projectiveResolution X) (projectiveResolution Q) (n + 1))

/-- The first reader preserves the original second-resolution total augmentation. -/
@[reassoc]
theorem projectiveBifunctorFirstDerivedReader_augmentation
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ) :
    (projectiveBifunctorFirstDerivedReader F P Q n).hom ≫
      (P.isoLeftDerivedObj (F.flip.obj Y) n).hom ≫
        (HomologicalComplex.homologyMapIso
          (projectiveResolutionBifunctorRightSingleTotalIso F P Q) n).hom =
            HomologicalComplex.homologyMap
              (projectiveResolutionBifunctorRightTotalAugmentation F P Q) n := by
  dsimp only [projectiveBifunctorFirstDerivedReader, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, asIso_hom]

/-- The second reader preserves the original first-resolution total augmentation. -/
@[reassoc]
theorem projectiveBifunctorSecondDerivedReader_augmentation
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ) :
    (projectiveBifunctorSecondDerivedReader F P Q n).hom ≫
      (Q.isoLeftDerivedObj (F.obj X) n).hom ≫
        (HomologicalComplex.homologyMapIso
          (projectiveResolutionBifunctorLeftSingleTotalIso F P Q) n).hom =
            HomologicalComplex.homologyMap
              (projectiveResolutionBifunctorLeftTotalAugmentation F P Q) n := by
  dsimp only [projectiveBifunctorSecondDerivedReader, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, asIso_hom]

end CategoryTheory.Functor
