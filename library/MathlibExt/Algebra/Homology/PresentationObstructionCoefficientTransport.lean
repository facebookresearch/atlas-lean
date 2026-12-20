/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TestPresentationObstructionClass
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Coefficient transport of presentation obstructions in independent universes

An additive coefficient functor maps kernel-valued Hom representatives through
the native kernel comparison. This map preserves the correction range and induces
the obstruction map by the native cokernel-to-range-quotient charts. The source and
target Hom universes stay independent. No kernel comparison is assumed invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (H : C ⥤ D) [H.Additive] (S : ShortComplex C) {U V : C} (B : U ⟶ V)

/-- Native additive Hom transport is followed by the actual coefficient kernel comparison. -/
def presentationKernelCoefficientMap (X : C) :
    (X ⟶ kernel B) →ₗ[ℤ] (H.obj X ⟶ kernel (H.map B)) :=
  (Linear.rightComp ℤ (H.obj X) (kernelComparison B H)).comp
    H.mapAddHom.toIntLinearMap

/-- Kernel-valued coefficient transport commutes with the original presentation inclusion. -/
theorem presentationKernelCoefficientMap_restrict (k : S.X₂ ⟶ kernel B) :
    presentationKernelCoefficientMap H B S.X₁ (S.f ≫ k) =
      H.map S.f ≫ presentationKernelCoefficientMap H B S.X₂ k := by
  change H.map (S.f ≫ k) ≫ kernelComparison B H =
    H.map S.f ≫ (H.map k ≫ kernelComparison B H)
  rw [H.map_comp, Category.assoc]

/-- Every original correction is sent to a correction in the mapped presentation. -/
theorem presentationKernelCoefficientMap_range :
    LinearMap.range (S.presentationCorrectionMap B).hom ≤
      Submodule.comap (presentationKernelCoefficientMap H B S.X₁)
        (LinearMap.range ((S.map H).presentationCorrectionMap (H.map B)).hom) := by
  intro k hk
  rcases hk with ⟨z, rfl⟩
  refine ⟨presentationKernelCoefficientMap H B S.X₂ z, ?_⟩
  change H.map S.f ≫ presentationKernelCoefficientMap H B S.X₂ z =
    presentationKernelCoefficientMap H B S.X₁ (S.f ≫ z)
  exact (presentationKernelCoefficientMap_restrict H S B z).symm

/-- Native quotient charts induce the complete obstruction map across independent Hom universes. -/
def presentationObstructionCoefficientMap :
    cokernel (S.presentationCorrectionMap B) →ₗ[ℤ]
      cokernel ((S.map H).presentationCorrectionMap (H.map B)) :=
  ((ModuleCat.cokernelIsoRangeQuotient
      ((S.map H).presentationCorrectionMap (H.map B))).inv.hom).comp
    (((LinearMap.range (S.presentationCorrectionMap B).hom).mapQ
      (LinearMap.range ((S.map H).presentationCorrectionMap (H.map B)).hom)
      (presentationKernelCoefficientMap H B S.X₁)
      (presentationKernelCoefficientMap_range H S B)).comp
        (ModuleCat.cokernelIsoRangeQuotient (S.presentationCorrectionMap B)).hom.hom)

/-- On every representative, the coefficient obstruction map is the actual Hom kernel comparison. -/
theorem presentationObstructionCoefficientMap_π (k : S.X₁ ⟶ kernel B) :
    presentationObstructionCoefficientMap H S B
        ((cokernel.π (S.presentationCorrectionMap B)) k) =
      (cokernel.π ((S.map H).presentationCorrectionMap (H.map B)))
        (presentationKernelCoefficientMap H B S.X₁ k) := by
  let r := S.presentationCorrectionMap B
  let r' := (S.map H).presentationCorrectionMap (H.map B)
  have h : (ModuleCat.cokernelIsoRangeQuotient r).hom ((cokernel.π r) k) =
      Submodule.Quotient.mk k := by
    exact congrArg (fun f => f k) (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom r)
  have h' : (ModuleCat.cokernelIsoRangeQuotient r').inv
      (Submodule.Quotient.mk (presentationKernelCoefficientMap H B S.X₁ k)) =
      (cokernel.π r') (presentationKernelCoefficientMap H B S.X₁ k) := by
    exact congrArg (fun f => f (presentationKernelCoefficientMap H B S.X₁ k))
      (ModuleCat.range_mkQ_cokernelIsoRangeQuotient_inv r')
  dsimp only [presentationObstructionCoefficientMap, LinearMap.comp_apply]
  rw [h, Submodule.mapQ_apply]
  exact h'

/-- The mapped stage restriction is the original restriction through the native kernel
comparison. -/
theorem presentationKernelRestriction_coefficient
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) :
    (S.map H).presentationKernelRestriction (H.map B) (H.map y) (H.map z)
        (by rw [← H.map_comp, hz, H.map_comp]) =
      presentationKernelCoefficientMap H B S.X₁
        (S.presentationKernelRestriction B y z hz) := by
  apply (cancel_mono (kernel.ι (H.map B))).1
  change _ = (H.map (S.presentationKernelRestriction B y z hz) ≫
    kernelComparison B H) ≫ kernel.ι (H.map B)
  rw [(S.map H).presentationKernelRestriction_ι, Category.assoc,
    kernelComparison_comp_ι, ← H.map_comp, S.presentationKernelRestriction_ι, H.map_comp]

/-- Coefficient transport computes the class of the actual mapped presentation-stage lift. -/
theorem presentationObstructionCoefficientMap_class
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) :
    presentationObstructionCoefficientMap H S B (S.presentationObstructionClass B y z hz) =
      (S.map H).presentationObstructionClass (H.map B) (H.map y) (H.map z)
        (by rw [← H.map_comp, hz, H.map_comp]) := by
  rw [presentationObstructionClass, presentationObstructionCoefficientMap_π,
    presentationKernelRestriction_coefficient]
  rfl

/-- Every original zero class remains zero under an arbitrary additive coefficient functor. -/
theorem presentationObstructionClass_coefficient_zero
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y)
    (h : S.presentationObstructionClass B y z hz = 0) :
    (S.map H).presentationObstructionClass (H.map B) (H.map y) (H.map z)
        (by rw [← H.map_comp, hz, H.map_comp]) = 0 := by
  rw [← presentationObstructionCoefficientMap_class H S B y z hz, h, map_zero]

end CategoryTheory.ShortComplex
