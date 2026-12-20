/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PresentationQuotientComparison
public import MathlibExt.Algebra.Homology.ProjectivePresentationObstruction

/-!
# Quotient morphisms retain the complete obstruction classes

The canonical presentation lift of a quotient map pulls back an actual stage
lift. Its complete class is independent of this choice. Projective presentations
therefore give natural obstruction maps on the full original-cokernel domains,
with no choice of a compatible family of presentation lifts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {D : Type u} [Category.{v} D] [Abelian D]
  {S T : ShortComplex D} {U V : D} (B : U ⟶ V)

/-- Precomposition with a quotient morphism preserves the full original cokernel kernel. -/
def presentationQuotientDomainMap (q : S.X₃ ⟶ T.X₃) :
    T.presentationLiftDomain B →ₗ[ℤ] S.presentationLiftDomain B :=
  ((Linear.leftComp ℤ V q).comp (T.presentationLiftDomain B).subtype).codRestrict _
    (fun y => by
      change (q ≫ y.val) ≫ cokernel.π B = 0
      rw [Category.assoc, y.property, comp_zero])

/-- Every quotient-domain representative is the original quotient precomposition. -/
@[simp]
theorem presentationQuotientDomainMap_val (q : S.X₃ ⟶ T.X₃)
    (y : T.presentationLiftDomain B) :
    (presentationQuotientDomainMap B q y).val = q ≫ y.val := rfl

/-- Canonical quotient pullback computes the class of the original pulled-back stage lift. -/
theorem projectivePresentationQuotientPullback_class [Projective S.X₂]
    (hT : T.ShortExact) (q : S.X₃ ⟶ T.X₃)
    (y : T.X₃ ⟶ V) (z : T.X₂ ⟶ U) (hz : z ≫ B = T.g ≫ y) :
    projectivePresentationQuotientPullback B hT q (T.presentationObstructionClass B y z hz) =
      S.presentationObstructionClass B (q ≫ y)
        ((S.projectivePresentationMapLift T hT q).τ₂ ≫ z)
        (by rw [Category.assoc, hz, ← Category.assoc,
          (S.projectivePresentationMapLift T hT q).comm₂₃,
          projectivePresentationMapLift_τ₃, Category.assoc]) := by
  have h := presentationObstructionPullback_class B
    (S.projectivePresentationMapLift T hT q) y z hz
  simpa only [projectivePresentationQuotientPullback,
    projectivePresentationMapLift_τ₃] using h

/-- Complete projective obstructions are natural in arbitrary quotient-object morphisms. -/
theorem projectivePresentationQuotientObstruction_naturality
    [Projective S.X₂] [Projective T.X₂] (hT : T.ShortExact)
    (q : S.X₃ ⟶ T.X₃) (y : T.presentationLiftDomain B) :
    projectivePresentationQuotientPullback B hT q
        (T.projectivePresentationObstruction B y.val y.property) =
      S.projectivePresentationObstruction B (presentationQuotientDomainMap B q y).val
        (presentationQuotientDomainMap B q y).property := by
  let s := S.projectivePresentationMapLift T hT q
  let z := T.projectivePresentationStageLift B y.val y.property
  have hz : z ≫ B = T.g ≫ y.val := T.projectivePresentationStageLift_comp B y.val y.property
  have hs : (s.τ₂ ≫ z) ≫ B = S.g ≫ (q ≫ y.val) := by
    rw [Category.assoc, hz, ← Category.assoc, s.comm₂₃,
      projectivePresentationMapLift_τ₃, Category.assoc]
  rw [T.projectivePresentationObstruction_eq_class B y.val y.property z hz,
    projectivePresentationQuotientPullback_class]
  exact (S.projectivePresentationObstruction_eq_class B
    (presentationQuotientDomainMap B q y).val
    (presentationQuotientDomainMap B q y).property (s.τ₂ ≫ z) hs).symm

/-- Actual quotient lifts commute with the complete quotient-domain precomposition. -/
theorem presentationQuotientDomainMap_lift [Projective S.X₂] [Projective T.X₂]
    (q : S.X₃ ⟶ T.X₃) (z : T.X₃ ⟶ U) :
    presentationQuotientDomainMap B q (T.presentationLiftIntoDomain B z) =
      S.presentationLiftIntoDomain B (q ≫ z) := by
  apply Subtype.ext
  change q ≫ (z ≫ B) = (q ≫ z) ≫ B
  rw [Category.assoc]

/-- The original quotient map gives a morphism of the two complete exact Hom rows. -/
def projectivePresentationQuotientRowMap [Projective S.X₂] [Projective T.X₂]
    (hS : S.ShortExact) (hT : T.ShortExact) (q : S.X₃ ⟶ T.X₃) :
    T.presentationLiftObstructionRow B hT ⟶ S.presentationLiftObstructionRow B hS where
  τ₁ := ModuleCat.ofHom (Linear.leftComp ℤ U q)
  τ₂ := ModuleCat.ofHom (presentationQuotientDomainMap B q)
  τ₃ := projectivePresentationQuotientPullback B hT q
  comm₁₂ := by
    apply ModuleCat.hom_ext
    ext z
    exact (presentationQuotientDomainMap_lift B q z).symm
  comm₂₃ := by
    apply ModuleCat.hom_ext
    ext y
    exact (projectivePresentationQuotientObstruction_naturality B hT q y).symm

end CategoryTheory.ShortComplex
