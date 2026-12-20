/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.PullbackRows
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-!
# Actual split charts of the presentation pullback

A lift of the first presentation through the second gives a section of
the actual pulled kernel row. Native exact splitting and biproduct data
then give its isomorphism with the second kernel plus the first projective
object. Every projection, inverse and relation-coordinate formula retains
the original two presentation maps and the actual lift.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe u v

namespace CategoryTheory.ProjectivePresentation.StableKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X : C} (P Q : ProjectivePresentation X)
  (u : P.p ⟶ Q.p) (hu : u ≫ Q.f = P.f)

/-- The actual presentation lift gives a section of the first pullback projection. -/
def pullbackSection : P.p ⟶ pullbackObject P Q :=
  pullback.lift (𝟙 P.p) u (by simpa only [Category.id_comp] using hu.symm)

/-- The section recovers the identity of the first original projective object. -/
@[reassoc (attr := simp)] lemma pullbackSection_fst :
    pullbackSection P Q u hu ≫ pullback.fst P.f Q.f = 𝟙 P.p :=
  pullback.lift_fst _ _ _

/-- Its second projection is the actual original presentation lift. -/
@[reassoc (attr := simp)] lemma pullbackSection_snd :
    pullbackSection P Q u hu ≫ pullback.snd P.f Q.f = u :=
  pullback.lift_snd _ _ _

/-- Native exact splitting constructs the retraction from the actual section. -/
def pullbackSplitting : (pullbackRow P Q).Splitting :=
  ShortComplex.Splitting.ofExactOfSection (pullbackRow P Q)
    (pullbackRow_shortExact P Q).exact (pullbackSection P Q u hu)
    (pullbackSection_fst P Q u hu) (pullbackRow_shortExact P Q).mono_f

/-- The actual native splitting yields the original kernel-plus-projective chart. -/
def pullbackChart : pullbackObject P Q ≅ kernel Q.f ⊞ P.p :=
  (pullbackSplitting P Q u hu).isoBinaryBiproduct

/-- The projective coordinate of the chart is the original first pullback projection. -/
@[reassoc (attr := simp)] lemma pullbackChart_hom_snd :
    (pullbackChart P Q u hu).hom ≫ biprod.snd = pullback.fst P.f Q.f := by
  change biprod.lift (pullbackSplitting P Q u hu).r (pullbackRow P Q).g ≫
    biprod.snd = (pullbackRow P Q).g
  exact biprod.lift_snd _ _

/-- The first chart coordinate is the retraction constructed by native splitting. -/
@[reassoc (attr := simp)] lemma pullbackChart_hom_fst :
    (pullbackChart P Q u hu).hom ≫ biprod.fst = (pullbackSplitting P Q u hu).r := by
  change biprod.lift (pullbackSplitting P Q u hu).r (pullbackRow P Q).g ≫
    biprod.fst = (pullbackSplitting P Q u hu).r
  exact biprod.lift_fst _ _

/-- The inverse kernel coordinate is the actual pulled kernel inclusion. -/
@[reassoc (attr := simp)] lemma pullbackChart_inl_inv :
    biprod.inl ≫ (pullbackChart P Q u hu).inv = (pullbackRow P Q).f := by
  change biprod.inl ≫ biprod.desc (pullbackRow P Q).f
    (pullbackSection P Q u hu) = (pullbackRow P Q).f
  exact biprod.inl_desc _ _

/-- The inverse projective coordinate is the constructed original lift section. -/
@[reassoc (attr := simp)] lemma pullbackChart_inr_inv :
    biprod.inr ≫ (pullbackChart P Q u hu).inv = pullbackSection P Q u hu := by
  change biprod.inr ≫ biprod.desc (pullbackRow P Q).f
    (pullbackSection P Q u hu) = pullbackSection P Q u hu
  exact biprod.inr_desc _ _

/-- The inverse chart retains the original projective projection. -/
@[reassoc (attr := simp)] lemma pullbackChart_inv_fst :
    (pullbackChart P Q u hu).inv ≫ pullback.fst P.f Q.f = biprod.snd := by
  apply biprod.hom_ext' <;>
    simp only [Category.assoc, pullbackChart_inl_inv, pullbackChart_inr_inv,
      pullbackChart_inl_inv_assoc, pullbackChart_inr_inv_assoc,
      pullbackRow_f_fst, pullbackSection_fst, biprod.inl_snd, biprod.inr_snd]

/-- The inverse second projection reads the actual relation inclusion and original lift. -/
@[reassoc (attr := simp)] lemma pullbackChart_inv_snd :
    (pullbackChart P Q u hu).inv ≫ pullback.snd P.f Q.f = biprod.desc (kernel.ι Q.f) u := by
  apply biprod.hom_ext' <;>
    simp only [Category.assoc, pullbackChart_inl_inv, pullbackChart_inr_inv,
      pullbackChart_inl_inv_assoc, pullbackChart_inr_inv_assoc,
      pullbackRow_f_snd, pullbackSection_snd, biprod.inl_desc, biprod.inr_desc]

/-- The native relation coordinate is the actual difference from the lifted first projection. -/
@[reassoc] lemma pullbackChart_hom_fst_inclusion :
    (pullbackChart P Q u hu).hom ≫ biprod.fst ≫ kernel.ι Q.f =
      pullback.snd P.f Q.f - pullback.fst P.f Q.f ≫ u := by
  have h := congrArg (fun m : pullbackObject P Q ⟶ pullbackObject P Q =>
    m ≫ pullback.snd P.f Q.f) (pullbackSplitting P Q u hu).r_f
  simp only [Category.assoc] at h
  change (pullbackSplitting P Q u hu).r ≫ (pullbackRow P Q).f ≫
      pullback.snd P.f Q.f =
    (𝟙 (pullbackObject P Q) - pullback.fst P.f Q.f ≫
      pullbackSection P Q u hu) ≫ pullback.snd P.f Q.f at h
  simp only [Category.assoc, pullbackRow_f_snd, Preadditive.sub_comp,
    Category.id_comp, pullbackRow_g, pullbackSection_snd] at h
  simpa only [Category.assoc, pullbackChart_hom_fst] using h

/-- The actual original lift section becomes the standard projective summand inclusion. -/
@[reassoc (attr := simp)] lemma pullbackSection_chart :
    pullbackSection P Q u hu ≫ (pullbackChart P Q u hu).hom = biprod.inr := by
  apply biprod.hom_ext
  · simp only [Category.assoc, pullbackChart_hom_fst, biprod.inr_fst]
    change (pullbackSplitting P Q u hu).s ≫ (pullbackSplitting P Q u hu).r = 0
    exact (pullbackSplitting P Q u hu).s_r
  · simp only [Category.assoc, pullbackChart_hom_snd,
      pullbackSection_fst, biprod.inr_snd]

/-- The original relation inclusion is the kernel summand of the actual split chart. -/
@[reassoc (attr := simp)] lemma pullbackRow_f_chart :
    (pullbackRow P Q).f ≫ (pullbackChart P Q u hu).hom = biprod.inl := by
  apply biprod.hom_ext
  · simp only [Category.assoc, pullbackChart_hom_fst, biprod.inl_fst]
    exact (pullbackSplitting P Q u hu).f_r
  · simp only [Category.assoc, pullbackChart_hom_snd, pullbackRow_f_fst, biprod.inl_snd]

/-- Projectivity of the original first object supplies an actual lift without an outcome premise. -/
def canonicalPullbackLift : P.p ⟶ Q.p := Projective.factorThru P.f Q.f

/-- The native projective lift retains the actual first presentation map. -/
@[reassoc (attr := simp)] lemma canonicalPullbackLift_comp :
    canonicalPullbackLift P Q ≫ Q.f = P.f := Projective.factorThru_comp _ _

/-- The native projective lift gives an actual canonical kernel-plus-projective chart. -/
def canonicalPullbackChart : pullbackObject P Q ≅ kernel Q.f ⊞ P.p :=
  pullbackChart P Q (canonicalPullbackLift P Q) (canonicalPullbackLift_comp P Q)

end CategoryTheory.ProjectivePresentation.StableKernel
