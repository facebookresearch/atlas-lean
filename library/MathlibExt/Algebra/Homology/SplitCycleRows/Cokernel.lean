/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRows.Complement
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# The native cokernel of the split homology section

The actual cokernel of the specified homology section has the two boundary
coordinates. Its inverse is the native cokernel descent of the computed
boundary projection, with the original quotient map retained explicitly.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.SplitCycleRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c}
  {e : ι ≃ ι} (R : SplitCycleRows K e)

/-- The actual cokernel of the specified termwise homology section is the boundary complement. -/
def sectionCokernelIso (i : ι) :
    R.boundaryComplement i ≅ cokernel (R.homologySection.f i) where
  hom := R.complementInclusion i ≫ cokernel.π _
  inv := cokernel.desc _ (R.complementProjection i)
    (R.homologySection_complementProjection i)
  hom_inv_id := by
    rw [Category.assoc, cokernel.π_desc]
    exact R.complementInclusion_projection i
  inv_hom_id := by
    apply (cancel_epi (cokernel.π (R.homologySection.f i))).1
    simp only [Category.assoc, cokernel.π_desc_assoc, Category.comp_id]
    exact R.factor_from_complement i (cokernel.π _) (cokernel.condition _)

/-- The forward isomorphism is computed from the actual boundary inclusion and quotient. -/
lemma sectionCokernelIso_hom (i : ι) :
    (R.sectionCokernelIso i).hom =
      R.complementInclusion i ≫ cokernel.π (R.homologySection.f i) := rfl

/-- The actual quotient map reads the computed boundary projection through the inverse. -/
@[reassoc]
lemma sectionCokernelIso_π_inv (i : ι) :
    cokernel.π (R.homologySection.f i) ≫ (R.sectionCokernelIso i).inv =
      R.complementProjection i :=
  cokernel.π_desc _ _ _

/-- The boundary projection followed by its actual quotient chart is the native quotient map. -/
lemma complementProjection_sectionCokernelIso_hom (i : ι) :
    R.complementProjection i ≫ (R.sectionCokernelIso i).hom =
      cokernel.π (R.homologySection.f i) := by
  rw [← R.sectionCokernelIso_π_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A specified section of the actual cokernel quotient, computed from its boundary chart. -/
def cokernelQuotientSection (i : ι) :
    cokernel (R.homologySection.f i) ⟶ K.X i :=
  (R.sectionCokernelIso i).inv ≫ R.complementInclusion i

/-- The computed section certifies that the native quotient is a split epimorphism. -/
lemma cokernelQuotientSection_π (i : ι) :
    R.cokernelQuotientSection i ≫ cokernel.π (R.homologySection.f i) = 𝟙 _ := by
  rw [cokernelQuotientSection, Category.assoc, ← R.sectionCokernelIso_hom,
    Iso.inv_hom_id]

/-- The first quotient coordinate is the original incoming boundary coordinate. -/
lemma sectionCokernelIso_π_inv_fst (i : ι) :
    cokernel.π (R.homologySection.f i) ≫ (R.sectionCokernelIso i).inv ≫ biprod.fst =
      (R.splitting₂ i).r ≫ (R.splitting₁ i).r := by
  rw [← Category.assoc, R.sectionCokernelIso_π_inv]
  exact R.complementProjection_fst i

/-- The second quotient coordinate is the original outgoing boundary map. -/
lemma sectionCokernelIso_π_inv_snd (i : ι) :
    cokernel.π (R.homologySection.f i) ≫ (R.sectionCokernelIso i).inv ≫ biprod.snd =
      R.d i := by
  rw [← Category.assoc, R.sectionCokernelIso_π_inv]
  exact R.complementProjection_snd i

/-- A native cokernel descent is computed on the boundary complement by its original map. -/
lemma sectionCokernelIso_hom_cokernelDesc {W : C} (i : ι) (f : K.X i ⟶ W)
    (hf : R.homologySection.f i ≫ f = 0) :
    (R.sectionCokernelIso i).hom ≫ cokernel.desc _ f hf =
      R.complementInclusion i ≫ f := by
  simp only [R.sectionCokernelIso_hom, Category.assoc, cokernel.π_desc]

/-- The incoming boundary generator has its actual quotient class. -/
lemma inl_sectionCokernelIso_hom (i : ι) :
    biprod.inl ≫ (R.sectionCokernelIso i).hom =
      (R.b i ≫ R.z i) ≫ cokernel.π (R.homologySection.f i) := by
  rw [R.sectionCokernelIso_hom, ← Category.assoc, R.inl_complementInclusion]

/-- The outgoing boundary generator has the quotient class of its specified section. -/
lemma inr_sectionCokernelIso_hom (i : ι) :
    biprod.inr ≫ (R.sectionCokernelIso i).hom =
      (R.splitting₂ i).s ≫ cokernel.π (R.homologySection.f i) := by
  rw [R.sectionCokernelIso_hom, ← Category.assoc, R.inr_complementInclusion]

end HomologicalComplex.SplitCycleRows
