/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRows.Projectors
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-!
# The actual boundary complement of split-cycle rows

The incoming and outgoing boundary terms form a specified binary biproduct.
Its inclusion and projection are computed from the given splittings, and
their complementary identity is the original term identity.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.SplitCycleRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c}
  {e : ι ≃ ι} (R : SplitCycleRows K e)

/-- The incoming and outgoing boundary summands in the original term. -/
def boundaryComplement (i : ι) : C := R.B i ⊞ R.B (e i)

/-- Include both boundary summands using the specified sections. -/
def complementInclusion (i : ι) : R.boundaryComplement i ⟶ K.X i :=
  biprod.desc (R.b i ≫ R.z i) (R.splitting₂ i).s

/-- Project onto the incoming and outgoing boundary coordinates. -/
def complementProjection (i : ι) : K.X i ⟶ R.boundaryComplement i :=
  biprod.lift ((R.splitting₂ i).r ≫ (R.splitting₁ i).r) (R.d i)

/-- The first inclusion is the actual incoming-boundary map. -/
lemma inl_complementInclusion (i : ι) :
    biprod.inl ≫ R.complementInclusion i = R.b i ≫ R.z i :=
  biprod.inl_desc _ _

/-- The second inclusion is the specified outgoing-boundary section. -/
lemma inr_complementInclusion (i : ι) :
    biprod.inr ≫ R.complementInclusion i = (R.splitting₂ i).s :=
  biprod.inr_desc _ _

/-- The first projection is the actual incoming-boundary coordinate. -/
lemma complementProjection_fst (i : ι) :
    R.complementProjection i ≫ biprod.fst =
      (R.splitting₂ i).r ≫ (R.splitting₁ i).r :=
  biprod.lift_fst _ _

/-- The second projection is the actual outgoing-boundary coordinate. -/
lemma complementProjection_snd (i : ι) :
    R.complementProjection i ≫ biprod.snd = R.d i :=
  biprod.lift_snd _ _

/-- Inclusion followed by projection fixes both specified boundary summands. -/
lemma complementInclusion_projection (i : ι) :
    R.complementInclusion i ≫ R.complementProjection i = 𝟙 (R.boundaryComplement i) := by
  apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
    simp only [complementInclusion, complementProjection, Category.assoc,
      biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst, biprod.lift_snd,
      (R.splitting₂ i).f_r_assoc, (R.splitting₁ i).f_r,
      (R.splitting₂ i).s_r_assoc, (R.splitting₂ i).s_g,
      R.zd, zero_comp, comp_zero, Category.id_comp, Category.comp_id,
      biprod.inl_fst, biprod.inr_fst, biprod.inl_snd, biprod.inr_snd]

/-- Projection followed by inclusion is the sum of the two boundary projectors. -/
lemma complementProjection_inclusion (i : ι) :
    R.complementProjection i ≫ R.complementInclusion i =
      R.boundaryProjector i + R.outgoingProjector i := by
  simp only [complementProjection, complementInclusion, biprod.lift_desc,
    boundaryProjector, outgoingProjector, Category.assoc]

/-- The boundary complement and chosen homology representatives exhaust the original term. -/
lemma complement_homology_identity (i : ι) :
    R.complementProjection i ≫ R.complementInclusion i + R.homologyProjector i =
      𝟙 (K.X i) := by
  rw [R.complementProjection_inclusion]
  simpa only [add_assoc, add_comm, add_left_comm] using R.projectors_sum i

/-- Every included boundary has zero specified homology coordinate. -/
lemma complementInclusion_homologyProjection (i : ι) :
    R.complementInclusion i ≫ R.homologyProjection.f i = 0 := by
  apply biprod.hom_ext'
  · simp only [complementInclusion, homologyProjection, Category.assoc,
      biprod.inl_desc_assoc, (R.splitting₂ i).f_r_assoc, R.bp, comp_zero]
  · simp only [complementInclusion, homologyProjection, Category.assoc,
      biprod.inr_desc_assoc, (R.splitting₂ i).s_r_assoc, comp_zero]

/-- The chosen homology section has zero incoming and outgoing boundary coordinates. -/
lemma homologySection_complementProjection (i : ι) :
    R.homologySection.f i ≫ R.complementProjection i = 0 := by
  apply biprod.hom_ext
  · simp only [homologySection, complementProjection, Category.assoc,
      biprod.lift_fst, (R.splitting₂ i).f_r_assoc, (R.splitting₁ i).s_r, comp_zero]
  · simp only [homologySection, complementProjection, Category.assoc,
      biprod.lift_snd, R.zd, comp_zero]

/-- A morphism with zero homology coordinate factors through the computed boundary complement. -/
lemma factor_through_complement {W : C} (i : ι) (f : W ⟶ K.X i)
    (hf : f ≫ R.homologyProjection.f i = 0) :
    f ≫ R.complementProjection i ≫ R.complementInclusion i = f := by
  have h := congrArg (fun t : K.X i ⟶ K.X i => f ≫ t)
    (R.complement_homology_identity i)
  simp only [R.homologyProjector_eq, Preadditive.comp_add,
    Category.assoc, Category.comp_id] at h
  have hp : f ≫ (R.homologyProjection.f i ≫ R.homologySection.f i) = 0 := by
    rw [← Category.assoc, hf, zero_comp]
  simpa only [hp, add_zero] using h

/-- A morphism killing the homology section factors through the computed boundary projection. -/
lemma factor_from_complement {W : C} (i : ι) (f : K.X i ⟶ W)
    (hf : R.homologySection.f i ≫ f = 0) :
    R.complementProjection i ≫ R.complementInclusion i ≫ f = f := by
  have h := congrArg (fun t : K.X i ⟶ K.X i => t ≫ f)
    (R.complement_homology_identity i)
  simp only [R.homologyProjector_eq, Preadditive.add_comp,
    Category.assoc, Category.id_comp] at h
  simpa only [hf, comp_zero, add_zero] using h

end HomologicalComplex.SplitCycleRows
