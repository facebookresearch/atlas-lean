/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredOriginalKernelContribution
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Filtration diagrams and separated kernel criteria

For increasing submodule families preserved by a linear map, the
quotient-map kernels and strictness obstructions form diagrams. Their
canonical projections form a natural transformation. For a separated
source family, vanishing of every quotient-map kernel is equivalent to
injectivity of the original map together with strictness at every level.
No finite-index or boundedness assumption is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN w

open CategoryTheory CategoryTheory.Limits

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  (f : M →ₗ[R] N)

/-- Refining both submodules gives a commuting square with identity
source and target maps. -/
def refinementSquare {F F' : Submodule R M} {G G' : Submodule R N}
    (hF : F ≤ F') (hG : G ≤ G') : StrictnessSquare f F G f F' G' where
  source := LinearMap.id
  target := LinearMap.id
  comm := rfl
  map_source := hF
  map_target := hG

private theorem refinementSquare_self (F : Submodule R M) (G : Submodule R N) :
    f.refinementSquare (le_refl F) (le_refl G) =
      StrictnessSquare.identity f F G := rfl

private theorem refinementSquare_comp {F₀ F₁ F₂ : Submodule R M}
    {G₀ G₁ G₂ : Submodule R N} (hF₀₁ : F₀ ≤ F₁) (hF₁₂ : F₁ ≤ F₂)
    (hG₀₁ : G₀ ≤ G₁) (hG₁₂ : G₁ ≤ G₂) :
    f.refinementSquare (hF₀₁.trans hF₁₂) (hG₀₁.trans hG₁₂) =
      (f.refinementSquare hF₀₁ hG₀₁).comp (f.refinementSquare hF₁₂ hG₁₂) := by
  apply StrictnessSquare.ext
  · rfl
  · rfl

section Diagrams

variable {I : Type w} [Preorder I]
  (F : I → Submodule R M) (G : I → Submodule R N)
  (hF : Monotone F) (hG : Monotone G)
  (h : ∀ i, F i ≤ (G i).comap f)

/-- Increasing filtrations give a diagram of strictness obstructions.
The transition maps are induced by the identity commuting squares. -/
def strictnessObstructionDiagram : I ⥤ ModuleCat.{uM} R where
  obj i := ModuleCat.of R (f.StrictnessObstruction (F i) (G i))
  map {i j} a := ModuleCat.ofHom
    (f.refinementSquare (hF a.le) (hG a.le)).obstructionMap
  map_id i := by
    apply ModuleCat.hom_ext
    change (f.refinementSquare (hF (le_refl i)) (hG (le_refl i))).obstructionMap =
      LinearMap.id
    have he : f.refinementSquare (hF (le_refl i)) (hG (le_refl i)) =
        StrictnessSquare.identity f (F i) (G i) := rfl
    rw [he]
    exact StrictnessSquare.obstructionMap_identity
  map_comp {i j k} a b := by
    apply ModuleCat.hom_ext
    change (f.refinementSquare (hF (a ≫ b).le) (hG (a ≫ b).le)).obstructionMap =
      ((f.refinementSquare (hF b.le) (hG b.le)).obstructionMap).comp
        (f.refinementSquare (hF a.le) (hG a.le)).obstructionMap
    have he : f.refinementSquare (hF (a ≫ b).le) (hG (a ≫ b).le) =
        (f.refinementSquare (hF a.le) (hG a.le)).comp
          (f.refinementSquare (hF b.le) (hG b.le)) := by
      apply StrictnessSquare.ext
      · rfl
      · rfl
    rw [he]
    exact (f.refinementSquare (hF a.le) (hG a.le)).obstructionMap_comp
      (f.refinementSquare (hF b.le) (hG b.le))

/-- Increasing compatible filtrations give a diagram of the kernels
of their quotient maps. No quotient kernel is prescribed in advance. -/
def filteredQuotientKernelDiagram : I ⥤ ModuleCat.{uM} R where
  obj i := ModuleCat.of R ((F i).mapQ (G i) f (h i)).ker
  map {i j} a := ModuleCat.ofHom
    ((f.refinementSquare (hF a.le) (hG a.le)).quotientKernelMap (h i) (h j))
  map_id i := by
    apply ModuleCat.hom_ext
    change (f.refinementSquare (hF (le_refl i)) (hG (le_refl i))).quotientKernelMap
      (h i) (h i) = LinearMap.id
    have he : f.refinementSquare (hF (le_refl i)) (hG (le_refl i)) =
        StrictnessSquare.identity f (F i) (G i) := rfl
    rw [he]
    exact StrictnessSquare.quotientKernelMap_identity (h i)
  map_comp {i j k} a b := by
    apply ModuleCat.hom_ext
    change (f.refinementSquare (hF (a ≫ b).le) (hG (a ≫ b).le)).quotientKernelMap
      (h i) (h k) =
      ((f.refinementSquare (hF b.le) (hG b.le)).quotientKernelMap (h j) (h k)).comp
        ((f.refinementSquare (hF a.le) (hG a.le)).quotientKernelMap (h i) (h j))
    have he : f.refinementSquare (hF (a ≫ b).le) (hG (a ≫ b).le) =
        (f.refinementSquare (hF a.le) (hG a.le)).comp
          (f.refinementSquare (hF b.le) (hG b.le)) := by
      apply StrictnessSquare.ext
      · rfl
      · rfl
    rw [he]
    exact (f.refinementSquare (hF a.le) (hG a.le)).quotientKernelMap_comp
      (f.refinementSquare (hF b.le) (hG b.le)) (h i) (h j) (h k)

/-- The canonical kernel-to-obstruction maps form a natural
transformation between the two filtration diagrams. -/
def kernelToObstructionNatTrans :
    f.filteredQuotientKernelDiagram F G hF hG h ⟶
      f.strictnessObstructionDiagram F G hF hG where
  app i := ModuleCat.ofHom (f.quotientKernelToObstruction (F i) (G i) (h i))
  naturality {i j} a := by
    apply ModuleCat.hom_ext
    exact ((f.refinementSquare (hF a.le) (hG a.le)).obstructionMap_kernelProjection
      (h i) (h j)).symm

/-- Every component of the natural obstruction projection is epic,
by the proved surjectivity of its quotient construction. -/
theorem kernelToObstructionNatTrans_app_epi (i : I) :
    Epi ((f.kernelToObstructionNatTrans F G hF hG h).app i) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  exact f.quotientKernelToObstruction_surjective (F i) (G i) (h i)

end Diagrams

section Separated

variable {I : Type w} (F : I → Submodule R M) (G : I → Submodule R N)
  (h : ∀ i, F i ≤ (G i).comap f)

/-- If every quotient-map kernel vanishes and the source filtration
is separated, then the original linear map is injective. -/
theorem injective_of_separated_quotientKernels
    (hsep : (⨅ i, F i) = ⊥)
    (hz : ∀ i, Subsingleton ((F i).mapQ (G i) f (h i)).ker) :
    Function.Injective f := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.eq_bot_iff.mpr
  intro x hx
  have hall : ∀ i, x ∈ F i := by
    intro i
    have he := (f.quotientKernel_subsingleton_iff (F i) (G i) (h i)).mp (hz i)
    have hpre : x ∈ (G i).comap f := by
      change f x ∈ G i
      change f x = 0 at hx
      rw [hx]
      exact (G i).zero_mem
    exact he ▸ hpre
  have hinf : x ∈ ⨅ i, F i := Submodule.mem_iInf.mpr hall
  rw [hsep] at hinf
  exact hinf

/-- For a separated source filtration, vanishing of every quotient-map
kernel is equivalent to original injectivity and levelwise strictness. -/
theorem separated_quotientKernels_iff_injective_and_strict
    (hsep : (⨅ i, F i) = ⊥) :
    (∀ i, Subsingleton ((F i).mapQ (G i) f (h i)).ker) ↔
      Function.Injective f ∧ ∀ i, f.IsStrictAt (F i) (G i) := by
  constructor
  · intro hz
    have hf := f.injective_of_separated_quotientKernels F G h hsep hz
    refine ⟨hf, ?_⟩
    intro i
    apply (f.isStrictAt_iff_preimage_eq_of_injective (F i) (G i) (h i) hf).mpr
    exact (f.quotientKernel_subsingleton_iff (F i) (G i) (h i)).mp (hz i)
  · rintro ⟨hf, hs⟩ i
    apply f.quotientKernel_subsingleton_of_strict (F i) (G i) (h i) (hs i)
    rw [LinearMap.ker_eq_bot.mpr hf]
    exact bot_le

/-- Vanishing of all strictness obstructions is exactly levelwise
strictness; separation and original injectivity are not needed here. -/
theorem all_strict_iff_obstructions_vanish :
    (∀ i, f.IsStrictAt (F i) (G i)) ↔
      ∀ i, Subsingleton (f.StrictnessObstruction (F i) (G i)) := by
  constructor
  · intro hs i
    exact (f.isStrictAt_iff_subsingleton_obstruction (F i) (G i) (h i)).mp (hs i)
  · intro hs i
    exact (f.isStrictAt_iff_subsingleton_obstruction (F i) (G i) (h i)).mpr (hs i)

end Separated

end LinearMap
