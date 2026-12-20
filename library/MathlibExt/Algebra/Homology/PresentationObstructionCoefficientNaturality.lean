/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PresentationObstructionCoefficientTransport
public import MathlibExt.Algebra.Homology.PresentationObstructionSourceNaturality
public import MathlibExt.Algebra.Homology.PresentationObstructionTargetNaturality

/-!
# Natural transformations of coefficient obstruction maps

A coefficient transformation changes both the presentation and the target map.
Pullback along its native short-complex morphism and pushforward along its target
square give the same obstruction map. The comparison uses all kernel-valued Hom
representatives and requires no component of the transformation to be invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (H H' : C ⥤ D) [H.Additive] [H'.Additive]
  (S : ShortComplex C) {U V : C} (B : U ⟶ V) (τ : H ⟶ H')

/-- Both coefficient routes agree on every original kernel-valued Hom representative. -/
theorem presentationKernelCoefficientMap_transformation (X : C) (k : X ⟶ kernel B) :
    τ.app X ≫ presentationKernelCoefficientMap H' B X k =
      presentationKernelCoefficientMap H B X k ≫
        kernel.map (H.map B) (H'.map B) (τ.app U) (τ.app V) (τ.naturality B).symm := by
  apply (cancel_mono (kernel.ι (H'.map B))).1
  calc
    (τ.app X ≫ presentationKernelCoefficientMap H' B X k) ≫ kernel.ι (H'.map B) =
        τ.app X ≫ H'.map (k ≫ kernel.ι B) := by
      change (τ.app X ≫ (H'.map k ≫ kernelComparison B H')) ≫
        kernel.ι (H'.map B) = _
      rw [Category.assoc,
        Category.assoc (H'.map k) (kernelComparison B H') (kernel.ι (H'.map B)),
        kernelComparison_comp_ι, ← H'.map_comp]
    _ = H.map (k ≫ kernel.ι B) ≫ τ.app U := (τ.naturality (k ≫ kernel.ι B)).symm
    _ = (presentationKernelCoefficientMap H B X k ≫
        kernel.map (H.map B) (H'.map B) (τ.app U) (τ.app V) (τ.naturality B).symm) ≫
          kernel.ι (H'.map B) := by
      change _ = ((H.map k ≫ kernelComparison B H) ≫
        kernel.map (H.map B) (H'.map B) (τ.app U) (τ.app V) (τ.naturality B).symm) ≫
          kernel.ι (H'.map B)
      rw [Category.assoc, kernel.lift_ι, ← Category.assoc,
        Category.assoc (H.map k) (kernelComparison B H) (kernel.ι (H.map B)),
        kernelComparison_comp_ι, ← H.map_comp]

/-- Pullback and pushforward of the coefficient map agree on the original cokernel
representatives. -/
theorem presentationObstructionCoefficientNaturality_π (k : S.X₁ ⟶ kernel B) :
    presentationObstructionPullback (H'.map B) (S.mapNatTrans τ)
        (presentationObstructionCoefficientMap H' S B
          ((cokernel.π (S.presentationCorrectionMap B)) k)) =
      (S.map H).presentationObstructionPushforward (H.map B) (H'.map B)
        (τ.app U) (τ.app V) (τ.naturality B).symm
        (presentationObstructionCoefficientMap H S B
          ((cokernel.π (S.presentationCorrectionMap B)) k)) := by
  rw [presentationObstructionCoefficientMap_π, presentationObstructionCoefficientMap_π]
  change (cokernel.π ((S.map H').presentationCorrectionMap (H'.map B)) ≫
      presentationObstructionPullback (H'.map B) (S.mapNatTrans τ))
        (presentationKernelCoefficientMap H' B S.X₁ k) =
    (cokernel.π ((S.map H).presentationCorrectionMap (H.map B)) ≫
      (S.map H).presentationObstructionPushforward (H.map B) (H'.map B)
        (τ.app U) (τ.app V) (τ.naturality B).symm)
          (presentationKernelCoefficientMap H B S.X₁ k)
  rw [presentationObstructionPullback_π, presentationObstructionPushforward_π]
  change (cokernel.π ((S.map H).presentationCorrectionMap (H'.map B)))
      (τ.app S.X₁ ≫ presentationKernelCoefficientMap H' B S.X₁ k) =
    (cokernel.π ((S.map H).presentationCorrectionMap (H'.map B)))
      (presentationKernelCoefficientMap H B S.X₁ k ≫
        kernel.map (H.map B) (H'.map B) (τ.app U) (τ.app V) (τ.naturality B).symm)
  rw [presentationKernelCoefficientMap_transformation]

/-- The two complete coefficient routes agree as linear maps in independent Hom universes. -/
theorem presentationObstructionCoefficientNaturality :
    (presentationObstructionPullback (H'.map B) (S.mapNatTrans τ)).hom.comp
        (presentationObstructionCoefficientMap H' S B) =
      ((S.map H).presentationObstructionPushforward (H.map B) (H'.map B)
        (τ.app U) (τ.app V) (τ.naturality B).symm).hom.comp
          (presentationObstructionCoefficientMap H S B) := by
  ext x
  have he := (ModuleCat.epi_iff_surjective (cokernel.π (S.presentationCorrectionMap B))).1
    (inferInstance : Epi (cokernel.π (S.presentationCorrectionMap B)))
  obtain ⟨k, rfl⟩ := he x
  exact presentationObstructionCoefficientNaturality_π H H' S B τ k

end CategoryTheory.ShortComplex
