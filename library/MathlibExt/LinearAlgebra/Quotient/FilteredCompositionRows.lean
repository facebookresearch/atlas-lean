/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionImage
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The image-to-composite-to-residual short exact row

For D₂ ≤ S + D₂ ≤ T, the submodule factor-kernel chain identifies with
(S + D₂)/D₂ → T/D₂ → T/(S + D₂). These identifications supply the middle
short exact row of the composition four-term sequence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uP

open CategoryTheory CategoryTheory.Limits

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  (F : Submodule R M) (G : Submodule R N) (H : Submodule R P)
  (hF : F ≤ G.comap f) (hG : G ≤ H.comap g)

/-- The three-stage factor-kernel chain for the composition denominators. -/
def compositionNativeKernelChain : ShortComplex (ModuleCat.{uM} R) :=
  ShortComplex.submoduleFactorKernelChain
    (le_sup_right : F ⊔ (g.comp f).ker ≤ G.comap f ⊔ (F ⊔ (g.comp f).ker))
    (f.filteredCompositionImage_le_preimage g F G H hF hG)

/-- The image cell identifies with the first factor kernel. -/
def compositionCellKernelIso :
    ModuleCat.of R (f.CompositionImageCell g F G) ≅
      (f.compositionNativeKernelChain g F G H hF hG).X₁ :=
  (Submodule.relativeQuotientKernelEquiv
    (le_sup_right : F ⊔ (g.comp f).ker ≤
      G.comap f ⊔ (F ⊔ (g.comp f).ker))).toModuleIso

/-- The composite obstruction identifies with the second factor kernel. -/
def compositionObstructionKernelIso :
    ModuleCat.of R ((g.comp f).StrictnessObstruction F H) ≅
      (f.compositionNativeKernelChain g F G H hF hG).X₂ :=
  (Submodule.relativeQuotientKernelEquiv
    (f.filteredCompositionDenominator_le_preimage g F G H hF hG)).toModuleIso

/-- The residual quotient identifies with the last factor kernel. -/
def compositionResidualKernelIso :
    ModuleCat.of R (f.CompositionResidual g F G H) ≅
      (f.compositionNativeKernelChain g F G H hF hG).X₃ :=
  (Submodule.relativeQuotientKernelEquiv
    (f.filteredCompositionImage_le_preimage g F G H hF hG)).toModuleIso

/-- Transport the factor-kernel chain to the image cell and quotient obstructions. -/
def compositionCellRow : ShortComplex (ModuleCat.{uM} R) :=
  let S := f.compositionNativeKernelChain g F G H hF hG
  let e₁ := f.compositionCellKernelIso g F G H hF hG
  let e₂ := f.compositionObstructionKernelIso g F G H hF hG
  let e₃ := f.compositionResidualKernelIso g F G H hF hG
  ShortComplex.mk (e₁.hom ≫ S.f ≫ e₂.inv) (e₂.hom ≫ S.g ≫ e₃.inv) (by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, S.zero_assoc, Limits.comp_zero])

/-- The transported row has its three quotient-to-kernel comparison isomorphisms. -/
def compositionCellRowIso :
    f.compositionCellRow g F G H hF hG ≅
      f.compositionNativeKernelChain g F G H hF hG :=
  ShortComplex.isoMk
    (f.compositionCellKernelIso g F G H hF hG)
    (f.compositionObstructionKernelIso g F G H hF hG)
    (f.compositionResidualKernelIso g F G H hF hG)
    (by simp [compositionCellRow, Category.assoc])
    (by simp [compositionCellRow, Category.assoc])

/-- The image-cell row is short exact. -/
theorem compositionCellRow_shortExact :
    (f.compositionCellRow g F G H hF hG).ShortExact := by
  apply (ShortComplex.shortExact_iff_of_iso
    (f.compositionCellRowIso g F G H hF hG)).mpr
  exact ShortComplex.submoduleFactorKernelChain_shortExact _ _

/-- The image-cell inclusion preserves the represented element of M. -/
theorem compositionCellRow_f_mk
    (x : G.comap f ⊔ (F ⊔ (g.comp f).ker)) :
    (f.compositionCellRow g F G H hF hG).f (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        (⟨(x : M), f.filteredCompositionImage_le_preimage g F G H hF hG x.property⟩ :
          H.comap (g.comp f)) := by
  apply (Submodule.relativeQuotientKernelEquiv
    (f.filteredCompositionDenominator_le_preimage g F G H hF hG)).injective
  change Submodule.relativeQuotientKernelEquiv _
      ((Submodule.relativeQuotientKernelEquiv _).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [Submodule.relativeQuotientKernelEquiv_mk,
    Submodule.relativeQuotientKernelEquiv_mk]

/-- The last cell-row map is the quotient projection onto the residual. -/
theorem compositionCellRow_g_mk (x : H.comap (g.comp f)) :
    (f.compositionCellRow g F G H hF hG).g (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk x : f.CompositionResidual g F G H) := by
  apply (Submodule.relativeQuotientKernelEquiv
    (f.filteredCompositionImage_le_preimage g F G H hF hG)).injective
  change Submodule.relativeQuotientKernelEquiv _
      ((Submodule.relativeQuotientKernelEquiv _).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [Submodule.factorKernelChainProjection_coe,
    Submodule.relativeQuotientKernelEquiv_mk, Submodule.factor_mk,
    Submodule.relativeQuotientKernelEquiv_mk]

/-- The transported last map equals the residual projection as a linear map. -/
theorem compositionCellRow_g :
    (f.compositionCellRow g F G H hF hG).g.hom =
      f.compositionResidualProjection g F G H := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ :=
    ((F ⊔ (g.comp f).ker).comap (H.comap (g.comp f)).subtype).mkQ_surjective x
  rw [f.compositionCellRow_g_mk, f.compositionResidualProjection_mk]

/-- The composition comparison factors through the second-isomorphism image cell. -/
theorem compositionObstructionMap_factor :
    f.compositionObstructionMap g F G H hG =
      (f.compositionCellRow g F G H hF hG).f.hom.comp
        ((f.compositionImageEquiv g F G).toLinearMap.comp
          (f.compositionImageFactor g F G)) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ :=
    ((F ⊔ f.ker).comap (G.comap f).subtype).mkQ_surjective x
  rw [f.compositionObstructionMap_mk, LinearMap.comp_apply, LinearMap.comp_apply,
    f.compositionImageFactor_mk, f.compositionImageEquiv_mk, f.compositionCellRow_f_mk]

end LinearMap
