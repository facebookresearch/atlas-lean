/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionNaturality
public import MathlibExt.LinearAlgebra.Quotient.FilteredStrictnessFamilies
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Filtration diagrams and reindexing of the composition sequence

Increasing families F, G and H give diagrams of composition contributions
and residuals. The two obstruction diagrams are reused from the filtered
strictness API. The three four-term maps are natural transformations.
Monotone reindexing preserves the residual diagram by a canonical
isomorphism with identity components.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uP uI uJ

open CategoryTheory CategoryTheory.Limits

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  {I : Type uI} [Preorder I]
  (F : I → Submodule R M) (G : I → Submodule R N) (H : I → Submodule R P)
  (hF : Monotone F) (hG : Monotone G) (hH : Monotone H)

/-- A filtration transition gives a composition square with identity component maps. -/
def compositionLevelSquare {i j : I} (h : i ≤ j) :
    FilteredCompositionSquare f g (F i) (G i) (H i) f g (F j) (G j) (H j) where
  source := LinearMap.id
  middle := LinearMap.id
  target := LinearMap.id
  comm_first := rfl
  comm_second := rfl
  map_source := hF h
  map_middle := hG h
  map_target := hH h

/-- The composition residuals form a filtration diagram. -/
def compositionResidualDiagram : I ⥤ ModuleCat.{uM} R where
  obj i := ModuleCat.of R (f.CompositionResidual g (F i) (G i) (H i))
  map {i j} a := ModuleCat.ofHom
    (f.compositionLevelSquare g F G H hF hG hH a.le).residualMap
  map_id i := by
    apply ModuleCat.hom_ext
    change (f.compositionLevelSquare g F G H hF hG hH (le_refl i)).residualMap =
      LinearMap.id
    have he : f.compositionLevelSquare g F G H hF hG hH (le_refl i) =
        FilteredCompositionSquare.identity f g (F i) (G i) (H i) := rfl
    rw [he]
    exact FilteredCompositionSquare.residualMap_identity
  map_comp {i j k} a b := by
    apply ModuleCat.hom_ext
    change (f.compositionLevelSquare g F G H hF hG hH (a ≫ b).le).residualMap =
      ((f.compositionLevelSquare g F G H hF hG hH b.le).residualMap).comp
        (f.compositionLevelSquare g F G H hF hG hH a.le).residualMap
    have he : f.compositionLevelSquare g F G H hF hG hH (a ≫ b).le =
        (f.compositionLevelSquare g F G H hF hG hH a.le).comp
          (f.compositionLevelSquare g F G H hF hG hH b.le) := rfl
    rw [he]
    exact FilteredCompositionSquare.residualMap_comp _ _

/-- Contributions to the comparison kernels form their own filtration diagram. -/
def compositionContributionDiagram : I ⥤ ModuleCat.{uM} R where
  obj i := ModuleCat.of R (f.CompositionKernelContribution g (F i) (G i))
  map {i j} a := ModuleCat.ofHom
    (f.compositionLevelSquare g F G H hF hG hH a.le).contributionMap
  map_id i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ :=
      (((F i ⊔ f.ker).comap ((G i).comap f).subtype).comap
        ((F i ⊔ (g.comp f).ker).comap ((G i).comap f).subtype).subtype).mkQ_surjective x
    rw [FilteredCompositionSquare.contributionMap_mk]
    all_goals rfl
  map_comp {i j k} a b := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ :=
      (((F i ⊔ f.ker).comap ((G i).comap f).subtype).comap
        ((F i ⊔ (g.comp f).ker).comap ((G i).comap f).subtype).subtype).mkQ_surjective x
    rw [LinearMap.comp_apply, FilteredCompositionSquare.contributionMap_mk,
      FilteredCompositionSquare.contributionMap_mk,
      FilteredCompositionSquare.contributionMap_mk]
    all_goals rfl

variable (hcomp : ∀ i, G i ≤ (H i).comap g)

/-- Comparison of f with g ∘ f is natural along the filtration. -/
def compositionObstructionTransformation :
    f.strictnessObstructionDiagram F G hF hG ⟶
      (g.comp f).strictnessObstructionDiagram F H hF hH where
  app i := ModuleCat.ofHom (f.compositionObstructionMap g (F i) (G i) (H i) (hcomp i))
  naturality {i j} a := by
    apply ModuleCat.hom_ext
    exact (FilteredCompositionSquare.obstructionMap_comparison
      (f.compositionLevelSquare g F G H hF hG hH a.le) (hcomp i) (hcomp j)).symm

/-- The residual projections are a natural transformation from the composite obstruction diagram. -/
def compositionResidualTransformation :
    (g.comp f).strictnessObstructionDiagram F H hF hH ⟶
      f.compositionResidualDiagram g F G H hF hG hH where
  app i := ModuleCat.ofHom (f.compositionResidualProjection g (F i) (G i) (H i))
  naturality {i j} a := by
    apply ModuleCat.hom_ext
    exact (FilteredCompositionSquare.residualMap_projection
      (f.compositionLevelSquare g F G H hF hG hH a.le)).symm

/-- The contribution injections are natural along the filtration. -/
def compositionContributionTransformation :
    f.compositionContributionDiagram g F G H hF hG hH ⟶
      f.strictnessObstructionDiagram F G hF hG where
  app i := (f.compositionImageRow g (F i) (G i)).f
  naturality {i j} a := by
    apply ModuleCat.hom_ext
    exact (FilteredCompositionSquare.contributionMap_inclusion
      (f.compositionLevelSquare g F G H hF hG hH a.le)).symm

/-- The two middle natural transformations compose to zero. -/
theorem compositionTransformations_zero :
    f.compositionObstructionTransformation g F G H hF hG hH hcomp ≫
      f.compositionResidualTransformation g F G H hF hG hH = 0 := by
  apply NatTrans.ext
  funext i
  apply ModuleCat.hom_ext
  exact f.compositionObstructionMap_residualProjection g (F i) (G i) (H i) (hcomp i)

/-- Every filtration level has the exact middle composition pair. -/
theorem compositionDiagram_exact_at (hsource : ∀ i, F i ≤ (G i).comap f) (i : I) :
    (f.compositionRightComplex g (F i) (G i) (H i) (hcomp i)).Exact :=
  f.compositionRightComplex_exact g (F i) (G i) (H i) (hsource i) (hcomp i)

variable {J : Type uJ} [Preorder J] (r : J → I) (hr : Monotone r)

/-- Monotone reindexing identifies the two residual diagrams by identity components. -/
def compositionResidualReindexIso :
    f.compositionResidualDiagram g (F ∘ r) (G ∘ r) (H ∘ r)
      (hF.comp hr) (hG.comp hr) (hH.comp hr) ≅
        hr.functor ⋙ f.compositionResidualDiagram g F G H hF hG hH :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j a
    simp only [Category.id_comp, Category.comp_id]
    rfl)

/-- Reindexing changes no residual representative. -/
theorem compositionResidualReindexIso_app (i : J) :
    (f.compositionResidualReindexIso g F G H hF hG hH r hr).hom.app i = 𝟙 _ := rfl

/-- A strict first map has strict composite at all levels exactly when all residuals vanish. -/
theorem compositionFiltration_strict_iff_residual
    (hsource : ∀ i, F i ≤ (G i).comap f) (hstrict : ∀ i, f.IsStrictAt (F i) (G i)) :
    (∀ i, (g.comp f).IsStrictAt (F i) (H i)) ↔
      ∀ i, Subsingleton (f.CompositionResidual g (F i) (G i) (H i)) := by
  constructor
  · intro h i
    exact (f.isStrictAt_comp_iff_residual g (F i) (G i) (H i)
      (hsource i) (hcomp i) (hstrict i)).mp (h i)
  · intro h i
    exact (f.isStrictAt_comp_iff_residual g (F i) (G i) (H i)
      (hsource i) (hcomp i) (hstrict i)).mpr (h i)

end LinearMap
