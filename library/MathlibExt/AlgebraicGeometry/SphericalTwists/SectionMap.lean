/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.FlatBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Restriction of pullbacks to a section

For a section `s` of a morphism of schemes `q : Y ⟶ X`, the natural map `q^* M ⟶ s_* M` (`rmap`).
When `s` is a closed immersion this map is an epimorphism (`epi_rmap`) and the direct image along
`s` is exact (`pushforward_exact`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.SectionMap

open PullbackSections SectionExt FlasqueModules

noncomputable section

variable {X Y : Scheme.{u}} (q : Y ⟶ X) (s : X ⟶ Y) (hs : s ≫ q = 𝟙 X)

-- A module is the direct image of its direct image along a section.
def secIso : 𝟭 X.Modules ≅ Scheme.Modules.pushforward s ⋙ Scheme.Modules.pushforward q :=
  (Scheme.Modules.pushforwardId X).symm ≪≫ Scheme.Modules.pushforwardCongr hs.symm ≪≫
    (Scheme.Modules.pushforwardComp s q).symm

include hs in
lemma pre_eq (U : X.Opens) : s ⁻¹ᵁ (q ⁻¹ᵁ U) = U := by
  change (s ≫ q) ⁻¹ᵁ U = U
  rw [hs]
  rfl

lemma secIso_app (M : X.Modules) (U : X.Opens) (m : Γ(M, U)) :
    ((secIso q s hs).hom.app M).app U m =
      M.presheaf.map (eqToHom (pre_eq q s hs U)).op m := rfl

/-- **Restriction of a pullback to a section.** Let `q : Y ⟶ X` be a morphism of schemes and
`s : X ⟶ Y` a section of it. The natural map `q^* M ⟶ s_* M` for module sheaves `M` on `X` that
corresponds by adjunction to the isomorphism `M ≅ q_* (s_* M)`. -/
def rmap : Scheme.Modules.pullback q ⟶ Scheme.Modules.pushforward s where
  app M := ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _).symm
    ((secIso q s hs).hom.app M)
  naturality M N f := by
    rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
    congr 1
    exact (secIso q s hs).hom.naturality f

lemma homEquiv_rmap (M : X.Modules) : (Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _
    ((rmap q s hs).app M) = (secIso q s hs).hom.app M := Equiv.apply_symm_apply _ _

include hs in
lemma pre_le {U : X.Opens} {V : Y.Opens} (h : V ≤ q ⁻¹ᵁ U) : s ⁻¹ᵁ V ≤ U := by
  intro x hx
  have h1 := h hx
  have h2 : q (s x) = x := by
    rw [← Scheme.Hom.comp_apply, hs]
    rfl
  change q (s x) ∈ U at h1
  rwa [h2] at h1

lemma rmap_pull {U : X.Opens} {V : Y.Opens} (h : V ≤ q ⁻¹ᵁ U) (M : X.Modules) (m : Γ(M, U)) :
    (((rmap q s hs).app M).app V (pull q h M m) : Γ(M, s ⁻¹ᵁ V)) =
      M.presheaf.map (homOfLE (pre_le q s hs h)).op m := by
  have h1 := homEquiv_rmap q s hs M
  rw [Adjunction.homEquiv_unit] at h1
  have h2 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c U) h1) m)
  have h3 := congr($(((rmap q s hs).app M).mapPresheaf.naturality (homOfLE h).op)
    (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M).app U m))
  refine h3.trans ?_
  refine (congrArg (((Scheme.Modules.pushforward s).obj M).presheaf.map (homOfLE h).op) h2).trans ?_
  refine (congrArg (M.presheaf.map (homOfLE (s.preimage_mono h)).op)
    (secIso_app q s hs M U m)).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans ?_
  exact (congr($(M.presheaf.map_comp _ _) m)).symm

lemma eq_of_forall_notMem (M : X.Modules) {U : X.Opens} (hU : ∀ x, x ∉ U) (a b : Γ(M, U)) :
    a = b :=
  TopCat.Presheaf.section_ext (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab.{u} X) U a b
    fun x hx => absurd hx (hU x)

-- The complement of the image of a closed section.
def offO [IsClosedImmersion s] : Y.Opens :=
  ⟨(Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl⟩

lemma notMem_pre_offO [IsClosedImmersion s] {W : Y.Opens} (h : W ≤ offO s) (x : X) :
    x ∉ s ⁻¹ᵁ W := fun hx => h hx ⟨x, rfl⟩

/-- **Restriction to a closed section is an epimorphism.** Let `q : Y ⟶ X` be a morphism of schemes
and `s : X ⟶ Y` a section of it that is a closed immersion. The map `q^* M ⟶ s_* M` (`rmap`) is an
epimorphism for every module sheaf `M` on `X`. -/
lemma epi_rmap [IsClosedImmersion s] (M : X.Modules) : Epi ((rmap q s hs).app M) := by
  refine (Scheme.Modules.Hom.epi_iff_locallySurjective _).2 fun W t z hz => ?_
  change Γ(M, s ⁻¹ᵁ W) at t
  by_cases hzs : z ∈ Set.range s
  · obtain ⟨x, rfl⟩ := hzs
    have hx : q (s x) = x := by
      rw [← Scheme.Hom.comp_apply, hs]
      rfl
    refine ⟨W ⊓ q ⁻¹ᵁ (s ⁻¹ᵁ W), inf_le_left, ⟨hz, ?_⟩, pull q inf_le_right M t, ?_⟩
    · change q (s x) ∈ s ⁻¹ᵁ W
      rw [hx]
      exact hz
    · exact rmap_pull q s hs _ M t
  · exact ⟨W ⊓ offO s, inf_le_left, ⟨hz, hzs⟩, 0,
      eq_of_forall_notMem M (notMem_pre_offO s inf_le_right) _ _⟩

include hs in
lemma pushforward_epi [IsClosedImmersion s] {M N : X.Modules} (φ : M ⟶ N) [Epi φ] :
    Epi ((Scheme.Modules.pushforward s).map φ) := by
  refine (Scheme.Modules.Hom.epi_iff_locallySurjective _).2 fun W t z hz => ?_
  change Γ(N, s ⁻¹ᵁ W) at t
  by_cases hzs : z ∈ Set.range s
  · obtain ⟨x, rfl⟩ := hzs
    have hx : q (s x) = x := by
      rw [← Scheme.Hom.comp_apply, hs]
      rfl
    obtain ⟨U', i, hxU, m, hm⟩ := (Scheme.Modules.Hom.epi_iff_locallySurjective φ).1 inferInstance
      (s ⁻¹ᵁ W) t x hz
    have h1 : s ⁻¹ᵁ (W ⊓ q ⁻¹ᵁ U') ≤ U' := pre_le q s hs inf_le_right
    refine ⟨W ⊓ q ⁻¹ᵁ U', inf_le_left, ⟨hz, ?_⟩, M.presheaf.map (homOfLE h1).op m, ?_⟩
    · change q (s x) ∈ U'
      rw [hx]
      exact hxU
    · have h2 := congr($(φ.mapPresheaf.naturality (homOfLE h1).op) m)
      refine h2.trans ?_
      refine (congrArg (N.presheaf.map (homOfLE h1).op) hm).trans ?_
      refine (ConcreteCategory.comp_apply _ _ _).symm.trans ?_
      exact (congr($(N.presheaf.map_comp _ _) t)).symm
  · exact ⟨W ⊓ offO s, inf_le_left, ⟨hz, hzs⟩, 0,
      eq_of_forall_notMem N (notMem_pre_offO s inf_le_right) _ _⟩

include hs in
/-- **Direct image along a closed section.** Let `q : Y ⟶ X` be a morphism of schemes and
`s : X ⟶ Y` a section of it that is a closed immersion. The direct image `s_*` of module sheaves
preserves finite colimits. -/
lemma pushforward_exact [IsClosedImmersion s] :
    PreservesFiniteColimits (Scheme.Modules.pushforward s) := by
  have h1 : PreservesFiniteLimits (Scheme.Modules.pushforward s) := inferInstance
  refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun S hS => ?_
  have := hS.epi_g
  exact ⟨((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).1 h1 S hS).1,
    pushforward_epi q s hs S.g⟩

end

end MathlibExt.AlgebraicGeometry.SectionMap
