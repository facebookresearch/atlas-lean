/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.JointMaps
public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.SplitCharts
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# The native pullback chart of the joint relation kernel

Mathlib identifies the common pullback with the kernel of the difference
of the two presentation maps. Negating the second original biproduct
coordinate converts the joint sum map to that difference map. Native
kernel mapping and uniqueness then identify the joint kernel with the
original common pullback. The two projection characteristics retain the
first coordinate and the negative second coordinate of the joint inclusion.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe u v

namespace CategoryTheory.ProjectivePresentation.StableKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X : C} (P Q : ProjectivePresentation X)

/-- The original difference map whose kernel is the native presentation pullback. -/
def differencePresentationMap : P.p ⊞ Q.p ⟶ X := biprod.desc P.f (-Q.f)

/-- The native pullback-kernel universal property gives the actual difference-kernel chart. -/
def differenceKernelChart : pullbackObject P Q ≅ kernel (differencePresentationMap P Q) :=
  (Abelian.PullbackToBiproductIsKernel.isLimitPullbackToBiproduct P.f Q.f).
    conePointUniqueUpToIso (kernelIsKernel (differencePresentationMap P Q))

/-- The native chart has the two original common-pullback projections as its inclusion data. -/
@[reassoc (attr := simp)] lemma differenceKernelChart_inclusion :
    (differenceKernelChart P Q).hom ≫ kernel.ι (differencePresentationMap P Q) =
      biprod.lift (pullback.fst P.f Q.f) (pullback.snd P.f Q.f) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- The inverse native chart carries the original pair of projections to the kernel inclusion. -/
@[reassoc (attr := simp)] lemma differenceKernelChart_inverse_inclusion :
    (differenceKernelChart P Q).inv ≫
        biprod.lift (pullback.fst P.f Q.f) (pullback.snd P.f Q.f) =
      kernel.ι (differencePresentationMap P Q) := by
  rw [← differenceKernelChart_inclusion P Q, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- Negation of the original second coordinate is its own native biproduct inverse. -/
def jointSignIso : P.p ⊞ Q.p ≅ P.p ⊞ Q.p where
  hom := biprod.map (𝟙 P.p) (-𝟙 Q.p)
  inv := biprod.map (𝟙 P.p) (-𝟙 Q.p)
  hom_inv_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [Category.assoc, biprod.inl_map, biprod.inr_map,
        biprod.inl_map_assoc, biprod.inr_map_assoc, biprod.inl_fst,
        biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
        Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
        Category.id_comp, Category.comp_id, zero_comp, comp_zero]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [Category.assoc, biprod.inl_map, biprod.inr_map,
        biprod.inl_map_assoc, biprod.inr_map_assoc, biprod.inl_fst,
        biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
        Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
        Category.id_comp, Category.comp_id, zero_comp, comp_zero]

/-- The sign chart retains the original first biproduct projection. -/
@[reassoc (attr := simp)] lemma jointSignIso_hom_fst :
    (jointSignIso P Q).hom ≫ biprod.fst = biprod.fst := by
  apply biprod.hom_ext' <;>
    simp only [jointSignIso, Category.assoc, biprod.inl_map, biprod.inr_map,
      biprod.inl_map_assoc, biprod.inr_map_assoc, biprod.inl_fst, biprod.inr_fst,
      Category.id_comp, Preadditive.neg_comp, zero_comp, neg_zero]

/-- The second projection is the negative original second coordinate. -/
@[reassoc (attr := simp)] lemma jointSignIso_hom_snd :
    (jointSignIso P Q).hom ≫ biprod.snd = -biprod.snd := by
  apply biprod.hom_ext' <;>
    simp only [jointSignIso, Category.assoc, biprod.inl_map, biprod.inr_map,
      biprod.inl_map_assoc, biprod.inr_map_assoc, biprod.inl_snd, biprod.inr_snd,
      Category.id_comp, Preadditive.neg_comp, Preadditive.comp_neg,
      Category.comp_id, neg_zero]

/-- The actual sign change converts the difference map into the original joint sum map. -/
@[reassoc] lemma jointSignIso_differenceMap :
    (jointSignIso P Q).hom ≫ differencePresentationMap P Q = (jointPresentation P Q).f := by
  apply biprod.hom_ext' <;>
    simp only [jointSignIso, differencePresentationMap, Category.assoc,
      biprod.inl_map_assoc, biprod.inr_map_assoc, biprod.inl_desc, biprod.inr_desc,
      jointPresentation_inl, jointPresentation_inr, Category.id_comp,
      Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]

/-- Native kernel mapping constructs the sum-to-difference relation-kernel chart. -/
def jointDifferenceKernelIso :
    kernel (jointPresentation P Q).f ≅ kernel (differencePresentationMap P Q) :=
  kernel.mapIso (jointPresentation P Q).f (differencePresentationMap P Q)
    (jointSignIso P Q) (Iso.refl X)
    (by simpa only [Iso.refl_hom, Category.comp_id] using
      (jointSignIso_differenceMap P Q).symm)

/-- The mapped kernel chart retains the original sign change on the joint inclusion. -/
@[reassoc (attr := simp)] lemma jointDifferenceKernelIso_inclusion :
    (jointDifferenceKernelIso P Q).hom ≫ kernel.ι (differencePresentationMap P Q) =
      kernel.ι (jointPresentation P Q).f ≫ (jointSignIso P Q).hom :=
  kernel.lift_ι _ _ _

/-- The actual joint relation kernel is the original common presentation pullback. -/
def jointKernelPullbackIso : kernel (jointPresentation P Q).f ≅ pullbackObject P Q :=
  jointDifferenceKernelIso P Q ≪≫ (differenceKernelChart P Q).symm

/-- The constructed joint-kernel chart retains the full pair of original signed coordinates. -/
@[reassoc] lemma jointKernelPullbackIso_inclusion :
    (jointKernelPullbackIso P Q).hom ≫
        biprod.lift (pullback.fst P.f Q.f) (pullback.snd P.f Q.f) =
      kernel.ι (jointPresentation P Q).f ≫ (jointSignIso P Q).hom := by
  simp only [jointKernelPullbackIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    differenceKernelChart_inverse_inclusion, jointDifferenceKernelIso_inclusion]

/-- Its first native projection is the original first coordinate of the joint inclusion. -/
@[reassoc (attr := simp)] lemma jointKernelPullbackIso_fst :
    (jointKernelPullbackIso P Q).hom ≫ pullback.fst P.f Q.f =
      kernel.ι (jointPresentation P Q).f ≫ biprod.fst := by
  have h := congrArg (fun f : kernel (jointPresentation P Q).f ⟶ P.p ⊞ Q.p =>
    f ≫ biprod.fst) (jointKernelPullbackIso_inclusion P Q)
  simpa only [Category.assoc, biprod.lift_fst, jointSignIso_hom_fst] using h

/-- Its second projection is the negative second coordinate of the original joint inclusion. -/
@[reassoc (attr := simp)] lemma jointKernelPullbackIso_snd :
    (jointKernelPullbackIso P Q).hom ≫ pullback.snd P.f Q.f =
      -(kernel.ι (jointPresentation P Q).f ≫ biprod.snd) := by
  have h := congrArg (fun f : kernel (jointPresentation P Q).f ⟶ P.p ⊞ Q.p =>
    f ≫ biprod.snd) (jointKernelPullbackIso_inclusion P Q)
  simpa only [Category.assoc, biprod.lift_snd, jointSignIso_hom_snd,
    Preadditive.comp_neg] using h

/-- The actual joint kernel consequently has the native second-kernel/first-projective chart. -/
def jointKernelSplitIso (s : P.p ⟶ Q.p) (hs : s ≫ Q.f = P.f) :
    kernel (jointPresentation P Q).f ≅ kernel Q.f ⊞ P.p :=
  jointKernelPullbackIso P Q ≪≫ pullbackChart P Q s hs

end CategoryTheory.ProjectivePresentation.StableKernel
