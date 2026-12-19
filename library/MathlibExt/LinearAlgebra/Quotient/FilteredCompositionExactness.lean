/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionRows

/-!
# The exact four-term sequence for filtered composition

The contribution quotient maps into O(f), which maps into O(g ∘ f) and then
onto the composition residual. Exactness follows from two short exact
submodule rows and the second-isomorphism image cell. The construction applies to every compatible
pair of filtered linear maps.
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

/-- The image factor followed by the second isomorphism maps O(f) onto the image cell. -/
def compositionToCell :
    ModuleCat.of R (f.StrictnessObstruction F G) ⟶
      ModuleCat.of R (f.CompositionImageCell g F G) :=
  (f.compositionImageRow g F G).g ≫ (f.compositionImageEquiv g F G).toModuleIso.hom

/-- The comparison equals the image-cell surjection followed by its inclusion. -/
theorem compositionObstructionMap_eq_toCell :
    ModuleCat.ofHom (f.compositionObstructionMap g F G H hG) =
      f.compositionToCell g F G ≫ (f.compositionCellRow g F G H hF hG).f := by
  apply ModuleCat.hom_ext
  exact f.compositionObstructionMap_factor g F G H hF hG

/-- The first half of the four-term sequence has the contribution quotient at the left. -/
def compositionLeftComplex : ShortComplex (ModuleCat.{uM} R) :=
  ShortComplex.mk (f.compositionImageRow g F G).f
    (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG)) (by
      rw [f.compositionObstructionMap_eq_toCell g F G H hF hG, compositionToCell,
        Category.assoc, ← Category.assoc,
        (f.compositionImageRow g F G).zero, Limits.zero_comp])

/-- The second half of the four-term sequence ends in the residual quotient. -/
def compositionRightComplex : ShortComplex (ModuleCat.{uM} R) :=
  ShortComplex.mk (ModuleCat.ofHom (f.compositionObstructionMap g F G H hG))
    (ModuleCat.ofHom (f.compositionResidualProjection g F G H)) (by
      apply ModuleCat.hom_ext
      exact f.compositionObstructionMap_residualProjection g F G H hG)

/-- The left complex is compared with its nested quotient row by identity on the first two terms. -/
def compositionLeftComparison :
    f.compositionImageRow g F G ⟶ f.compositionLeftComplex g F G H hF hG where
  τ₁ := 𝟙 _
  τ₂ := 𝟙 _
  τ₃ := (f.compositionImageEquiv g F G).toModuleIso.hom ≫
    (f.compositionCellRow g F G H hF hG).f
  comm₁₂ := by simp [compositionLeftComplex]
  comm₂₃ := by
    change 𝟙 _ ≫ ModuleCat.ofHom (f.compositionObstructionMap g F G H hG) = _
    rw [Category.id_comp, f.compositionObstructionMap_eq_toCell g F G H hF hG,
      compositionToCell, Category.assoc]

/-- The right complex maps to the short exact image-cell row. -/
def compositionRightComparison :
    f.compositionRightComplex g F G H hG ⟶
      f.compositionCellRow g F G H hF hG where
  τ₁ := f.compositionToCell g F G
  τ₂ := 𝟙 _
  τ₃ := 𝟙 _
  comm₁₂ := by
    change f.compositionToCell g F G ≫ _ =
      ModuleCat.ofHom (f.compositionObstructionMap g F G H hG) ≫ 𝟙 _
    rw [Category.comp_id, f.compositionObstructionMap_eq_toCell g F G H hF hG]
  comm₂₃ := by
    simp only [Category.id_comp, Category.comp_id]
    apply ModuleCat.hom_ext
    exact f.compositionCellRow_g g F G H hF hG

/-- The contribution quotient injects into O(f). -/
theorem compositionLeftComplex_mono_f :
    Mono (f.compositionLeftComplex g F G H hF hG).f := by
  exact (f.compositionImageRow_shortExact g F G).mono_f

/-- The residual projection is epic. -/
theorem compositionRightComplex_epi_g :
    Epi (f.compositionRightComplex g F G H hG).g := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  exact f.compositionResidualProjection_surjective g F G H

/-- The contribution-to-obstruction-to-composite complex is exact. -/
theorem compositionLeftComplex_exact :
    (f.compositionLeftComplex g F G H hF hG).Exact := by
  let φ := f.compositionLeftComparison g F G H hF hG
  letI : Epi φ.τ₁ := by change Epi (𝟙 _); infer_instance
  letI : IsIso φ.τ₂ := by change IsIso (𝟙 _); infer_instance
  letI : Mono (f.compositionCellRow g F G H hF hG).f :=
    (f.compositionCellRow_shortExact g F G H hF hG).mono_f
  letI : Mono φ.τ₃ := by
    change Mono ((f.compositionImageEquiv g F G).toModuleIso.hom ≫
      (f.compositionCellRow g F G H hF hG).f)
    infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp
    (f.compositionImageRow_shortExact g F G).exact

/-- The obstruction-to-composite-to-residual complex is exact. -/
theorem compositionRightComplex_exact :
    (f.compositionRightComplex g F G H hG).Exact := by
  let φ := f.compositionRightComparison g F G H hF hG
  letI : Epi (f.compositionImageRow g F G).g :=
    (f.compositionImageRow_shortExact g F G).epi_g
  letI : Epi φ.τ₁ := by
    change Epi ((f.compositionImageRow g F G).g ≫
      (f.compositionImageEquiv g F G).toModuleIso.hom)
    infer_instance
  letI : IsIso φ.τ₂ := by change IsIso (𝟙 _); infer_instance
  letI : Mono φ.τ₃ := by change Mono (𝟙 _); infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr
    (f.compositionCellRow_shortExact g F G H hF hG).exact

/-- Every composite-obstruction class killed by the residual has a preimage in O(f). -/
theorem compositionObstructionMap_range_eq_kernel :
    (f.compositionObstructionMap g F G H hG).range =
      (f.compositionResidualProjection g F G H).ker := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    exact congrArg (fun a => a y)
      (f.compositionObstructionMap_residualProjection g F G H hG)
  · intro x hx
    have he := (ShortComplex.moduleCat_exact_iff
      (f.compositionRightComplex g F G H hG)).mp
        (f.compositionRightComplex_exact g F G H hF hG)
    obtain ⟨y, hy⟩ := he x hx
    exact ⟨y, hy⟩

/-- The two middle maps of the four-term sequence agree as linear maps. -/
theorem compositionFourTerm_middle_map :
    (f.compositionLeftComplex g F G H hF hG).g.hom =
      (f.compositionRightComplex g F G H hG).f.hom := rfl

end LinearMap
