/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProjectivePresentationCoefficientFunctor
public import MathlibExt.Algebra.Homology.PresentationObstructionCoefficientTransport

/-!
# Coefficient squares for quotient-object correction transport

For any additive coefficient functor, the actual mapped presentation morphism
commutes with the correction-cokernel comparison. When the coefficient data earn
short exactness and projectivity, independence from the presentation lift turns
this square into naturality for the canonical quotient-object maps. Source and
target Hom universes remain independent throughout the linear-map comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] {S T : ShortComplex C} {U V : C} (B : U ⟶ V)

/-- Kernel-valued coefficient transport commutes with every original precomposition map. -/
theorem presentationKernelCoefficientMap_precomp {X Y : C} (q : X ⟶ Y)
    (k : Y ⟶ kernel B) :
    presentationKernelCoefficientMap F B X (q ≫ k) =
      F.map q ≫ presentationKernelCoefficientMap F B Y k := by
  change F.map (q ≫ k) ≫ kernelComparison B F =
    F.map q ≫ (F.map k ≫ kernelComparison B F)
  rw [F.map_comp, Category.assoc]

/-- The actual mapped presentation morphism retains the original coefficient-cokernel square. -/
theorem presentationCoefficientPullback_square (s : S ⟶ T) :
    (presentationObstructionCoefficientMap F S B).comp (presentationObstructionPullback B s).hom =
      (presentationObstructionPullback (F.map B) (F.mapShortComplex.map s)).hom.comp
        (presentationObstructionCoefficientMap F T B) := by
  ext x
  have he := (ModuleCat.epi_iff_surjective (cokernel.π (T.presentationCorrectionMap B))).1
    (inferInstance : Epi (cokernel.π (T.presentationCorrectionMap B)))
  obtain ⟨k, rfl⟩ := he x
  have hs : presentationObstructionPullback B s
      ((cokernel.π (T.presentationCorrectionMap B)) k) =
      (cokernel.π (S.presentationCorrectionMap B)) (s.τ₁ ≫ k) := by
    change (cokernel.π (T.presentationCorrectionMap B) ≫
      presentationObstructionPullback B s) k = _
    rw [presentationObstructionPullback_π]
    rfl
  change presentationObstructionCoefficientMap F S B
      (presentationObstructionPullback B s ((cokernel.π (T.presentationCorrectionMap B)) k)) =
    presentationObstructionPullback (F.map B) (F.mapShortComplex.map s)
      (presentationObstructionCoefficientMap F T B
        ((cokernel.π (T.presentationCorrectionMap B)) k))
  rw [hs, presentationObstructionCoefficientMap_π, presentationObstructionCoefficientMap_π]
  change (cokernel.π ((S.map F).presentationCorrectionMap (F.map B)))
      (presentationKernelCoefficientMap F B S.X₁ (s.τ₁ ≫ k)) =
    (cokernel.π ((T.map F).presentationCorrectionMap (F.map B)) ≫
      presentationObstructionPullback (F.map B) (F.mapShortComplex.map s))
        (presentationKernelCoefficientMap F B T.X₁ k)
  rw [presentationObstructionPullback_π]
  change (cokernel.π ((S.map F).presentationCorrectionMap (F.map B)))
      (presentationKernelCoefficientMap F B S.X₁ (s.τ₁ ≫ k)) =
    (cokernel.π ((S.map F).presentationCorrectionMap (F.map B)))
      (F.map s.τ₁ ≫ presentationKernelCoefficientMap F B T.X₁ k)
  rw [presentationKernelCoefficientMap_precomp]

variable [PreservesFiniteLimits F] (G : D ⥤ C) [G.PreservesEpimorphisms] (adj : F ⊣ G)

/-- Earned coefficient presentation data give naturality for the canonical quotient-object maps. -/
theorem projectivePresentationQuotientCoefficient_square [Projective S.X₂]
    (hT : T.ShortExact) (q : S.X₃ ⟶ T.X₃) :
    letI : F.IsLeftAdjoint := ⟨G, ⟨adj⟩⟩
    letI : Projective (S.map F).X₂ := adj.map_projective S.X₂ (inferInstance)
    (presentationObstructionCoefficientMap F S B).comp
        (projectivePresentationQuotientPullback B hT q).hom =
      (projectivePresentationQuotientPullback (F.map B)
        (hT.map_of_exact F) (F.map q)).hom.comp (presentationObstructionCoefficientMap F T B) := by
  letI : F.IsLeftAdjoint := ⟨G, ⟨adj⟩⟩
  letI : Projective (S.map F).X₂ := adj.map_projective S.X₂ (inferInstance)
  let s := S.projectivePresentationMapLift T hT q
  have hs : (F.mapShortComplex.map s).τ₃ = F.map q := by
    change F.map s.τ₃ = F.map q
    rw [projectivePresentationMapLift_τ₃]
  have hc := projectivePresentationQuotientPullback_eq (F.map B) (hT.map_of_exact F)
    (F.map q) (F.mapShortComplex.map s) hs
  calc
    _ = (presentationObstructionCoefficientMap F S B).comp
        (presentationObstructionPullback B s).hom := rfl
    _ = (presentationObstructionPullback (F.map B) (F.mapShortComplex.map s)).hom.comp
        (presentationObstructionCoefficientMap F T B) :=
      presentationCoefficientPullback_square F B s
    _ = _ := by rw [hc]

end CategoryTheory.ShortComplex
