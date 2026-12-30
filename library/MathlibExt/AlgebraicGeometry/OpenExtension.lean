/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineModuleExactness
public import MathlibExt.AlgebraicGeometry.SphericalTwists.SectionExt
public import MathlibExt.CategoryTheory.Triangulated.IteratedCone

import MathlibExt.AlgebraicGeometry.SchemeModulesEpi
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Restriction along an open immersion followed by pushforward

For an open immersion `f : Y ⟶ X`, `openExtension f` is the endofunctor of modules on `X` given by
restriction along `f` followed by pushforward; it comes with a natural map from the identity. For a
finite list of open immersions that cover `X`, the iterated cone of a complex of modules along these
maps is acyclic. The composition of two of these functors is the functor attached to an open
immersion whose image is the intersection of the two images.
-/

public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.OpenExtension

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open TopologicalSpace Opposite
open MathlibExt.CategoryTheory.Triangulated

variable {X Y Y' Y'' : Scheme.{u}}

/-- Restriction followed by pushforward, abbreviated from `SectionExt.cut`. -/
abbrev openExtension (f : Y ⟶ X) [IsOpenImmersion f] : X.Modules ⥤ X.Modules :=
  SectionExt.cut f

/-- The value of `openExtension f` is the pushforward of the restriction along `f`. -/
def openExtensionObjIso (f : Y ⟶ X) [IsOpenImmersion f] (M : X.Modules) :
    (Scheme.Modules.pushforward f).obj (M.restrict f) ≅ (openExtension f).obj M :=
  Iso.refl _

/-- The natural map to the pushforward of the restriction, abbreviated from `SectionExt.cutUnit`. -/
abbrev openExtensionUnit (f : Y ⟶ X) [IsOpenImmersion f] : 𝟭 X.Modules ⟶ openExtension f :=
  SectionExt.cutUnit f

/-- The sections of modules over an open subset, as a functor to abelian groups. -/
def sectionsOver (V : X.Opens) : X.Modules ⥤ AddCommGrpCat.{u} :=
  Scheme.Modules.toPresheaf X ⋙ (evaluation _ _).obj (op V)

instance sectionsOver_additive (V : X.Opens) : (sectionsOver V).Additive where
  map_add := rfl

/-- Sections over `V` of the pushforward of a restriction are sections over the part of `V` in the
image of the open immersion. -/
def openExtensionSectionsIso (f : Y ⟶ X) [IsOpenImmersion f] (V : X.Opens) :
    openExtension f ⋙ sectionsOver V ≅ sectionsOver (f ''ᵁ f ⁻¹ᵁ V) :=
  Iso.refl _

private theorem isIso_presheaf_map (M : X.Modules) {U V : X.Opens} (h : U ≤ V) (e : U = V) :
    IsIso (M.presheaf.map (homOfLE h).op) := by
  subst e
  have h₁ : (homOfLE h).op = 𝟙 (op U) := rfl
  rw [h₁, M.presheaf.map_id]
  infer_instance

private theorem image_preimage_eq (f : Y ⟶ X) [IsOpenImmersion f] {V : X.Opens}
    (h : V ≤ f.opensRange) : f ''ᵁ f ⁻¹ᵁ V = V := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
  exact inf_eq_right.2 h

/-- Over an open subset of the image, the natural map to the pushforward of the restriction is an
isomorphism on sections. -/
theorem isIso_unit_app {f : Y ⟶ X} [IsOpenImmersion f] {V : X.Opens} (h : V ≤ f.opensRange)
    (M : X.Modules) : IsIso (((openExtensionUnit f).app M).app V) :=
  isIso_presheaf_map M (f.image_preimage_le V) (image_preimage_eq f h)

/-- A complex of modules is acyclic if every point has an open neighbourhood such that the sections
over each of its open subsets form an acyclic complex. -/
theorem acyclic_of_sectionsOver (K : CochainComplex X.Modules ℤ)
    (h : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ ∀ V ≤ W,
      (((sectionsOver V).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic) :
    K.Acyclic := by
  intro n
  let S := K.sc' (n - 1) n (n + 1)
  rw [K.exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp), ShortComplex.exact_iff_epi_kernel_lift,
    Scheme.Modules.Hom.epi_iff_locallySurjective]
  intro U s x hx
  obtain ⟨W, hxW, hW⟩ := h x
  refine ⟨U ⊓ W, inf_le_left, ⟨hx, hxW⟩, ?_⟩
  let s' := (kernel S.g).presheaf.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op s
  have hex := (hW (U ⊓ W) inf_le_right) n
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.ab_exact_iff] at hex
  have hs' : S.g.app (U ⊓ W) ((kernel.ι S.g).app (U ⊓ W) s') = 0 :=
    congr($(kernel.condition S.g).app (U ⊓ W) s')
  obtain ⟨t, ht⟩ := hex ((kernel.ι S.g).app (U ⊓ W) s') hs'
  refine ⟨t, SectionExt.injective_app_of_mono (kernel.ι S.g) (U ⊓ W) ?_⟩
  have h₁ : (kernel.ι S.g).app (U ⊓ W) ((kernel.lift S.g S.f S.zero).app (U ⊓ W) t) =
      S.f.app (U ⊓ W) t :=
    congr($(kernel.lift_ι S.g S.f S.zero).app (U ⊓ W) t)
  exact h₁.trans ht

/-- The iterated cone of a complex of modules along a list of open immersions that covers the scheme
is acyclic. -/
theorem acyclic_iteratedCone {ι : Type*} (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ X)
    [∀ i, IsOpenImmersion (f i)] (l : List ι) (hl : ∀ x : X, ∃ i ∈ l, x ∈ (f i).opensRange)
    (K : CochainComplex X.Modules ℤ) :
    (iteratedCone (fun i ↦ openExtension (f i)) (fun i ↦ openExtensionUnit (f i)) l K).Acyclic := by
  refine acyclic_of_sectionsOver _ fun x ↦ ?_
  obtain ⟨j, hj, hx⟩ := hl x
  refine ⟨(f j).opensRange, hx, fun V hV ↦ ?_⟩
  exact acyclic_map_iteratedCone (fun i ↦ openExtension (f i)) (fun i ↦ openExtensionUnit (f i))
    (fun V : {V : X.Opens // V ≤ (f j).opensRange} ↦ sectionsOver V.1)
    (fun i V ↦ ⟨⟨f i ''ᵁ f i ⁻¹ᵁ V.1, (Scheme.Hom.image_preimage_le _ _).trans V.2⟩,
      ⟨openExtensionSectionsIso (f i) V.1⟩⟩) l j hj
    (fun V M ↦ isIso_unit_app V.2 M) K ⟨V, hV⟩

/-- The natural map to the pushforward of the restriction along `f` is an isomorphism on modules
that are themselves of this form for an open immersion with smaller image. -/
theorem isIso_unit_openExtension (f : Y ⟶ X) [IsOpenImmersion f] (g : Y' ⟶ X) [IsOpenImmersion g]
    (h : g.opensRange ≤ f.opensRange) (M : X.Modules) :
    IsIso ((openExtensionUnit f).app ((openExtension g).obj M)) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro V
  have h₁ : g ''ᵁ g ⁻¹ᵁ (f ''ᵁ f ⁻¹ᵁ V) = g ''ᵁ g ⁻¹ᵁ V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Hom.image_preimage_eq_opensRange_inf, ← inf_assoc, inf_eq_left.2 h]
  exact isIso_presheaf_map M
    (g.image_mono (g.preimage_mono (f.image_preimage_le V))) h₁

/-- Applying the functors attached to two open immersions, one after the other, amounts to applying
the functor attached to an open immersion whose image is the intersection of the two images. -/
theorem nonempty_openExtension_comp_iso (f : Y ⟶ X) [IsOpenImmersion f] (f' : Y' ⟶ X)
    [IsOpenImmersion f'] (g : Y'' ⟶ X) [IsOpenImmersion g]
    (h : g.opensRange = f.opensRange ⊓ f'.opensRange) (M : X.Modules) :
    Nonempty ((openExtension f).obj ((openExtension f').obj M) ≅ (openExtension g).obj M) := by
  have h₁ : IsIso ((openExtension f).map
      ((openExtension f').map ((openExtensionUnit g).app M))) := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro V
    refine isIso_unit_app (f := g) (V := f' ''ᵁ f' ⁻¹ᵁ (f ''ᵁ f ⁻¹ᵁ V)) ?_ M
    rw [h, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact le_inf (inf_le_right.trans inf_le_left) inf_le_left
  have h₂ := isIso_unit_openExtension f g (h.le.trans inf_le_left) M
  have h₃ := isIso_unit_openExtension f' g (h.le.trans inf_le_right) M
  exact ⟨asIso ((openExtension f).map ((openExtension f').map ((openExtensionUnit g).app M))) ≪≫
    (asIso ((openExtension f).map
      ((openExtensionUnit f').app ((openExtension g).obj M)))).symm ≪≫
    (asIso ((openExtensionUnit f).app ((openExtension g).obj M))).symm⟩

end MathlibExt.AlgebraicGeometry.OpenExtension
