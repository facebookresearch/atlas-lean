/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiFunctoriality
public import MathlibExt.AlgebraicGeometry.CompactSupportBetti
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

import MathlibExt.AlgebraicGeometry.BettiKunneth.ClosedRestriction

/-!
# Sections with compact support and direct images along closed embeddings

## Main results

* `sections_preservesFiniteLimits`: the functor of sections with compact support of rational
  sheaves is left exact.
* `directImage_shortExact`: direct image along a closed embedding is exact on rational sheaves.
* `sectionsDirectImageIso`: for a closed embedding `f`, the sections with compact support of `F`
  are those of `f_* F`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology

namespace MathlibExt.AlgebraicGeometry.GeometricVerdierDuality

open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.CompactSupportBetti

variable {Y Y' : TopCat.{0}}

/-- A point lies outside the support of a global section exactly when the section vanishes on a
neighbourhood of it. -/
theorem notMem_germSupport_iff (F : RationalSheaf Y) (s : GlobalSections F) (x : Y) :
    x ∉ germSupport F s ↔
      ∃ V : Opens Y, x ∈ V ∧ F.obj.map (homOfLE (le_top : V ≤ ⊤)).op s = 0 := by
  have h0 : x ∉ germSupport F s ↔ F.presheaf.germ ⊤ x trivial s = 0 := by
    simp [germSupport]
  rw [h0]
  constructor
  · intro h
    obtain ⟨W, hxW, iU, iV, hW⟩ := F.presheaf.germ_eq x trivial trivial s
      (0 : F.obj.obj (op ⊤)) (h.trans (map_zero _).symm)
    exact ⟨W, hxW, hW.trans (map_zero _)⟩
  · rintro ⟨V, hxV, hV⟩
    rw [← TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE (le_top : V ≤ ⊤)) x hxV s]
    exact (congrArg _ hV).trans (map_zero _)

/-- The support of a global section of a rational sheaf, that is, the set of points at which its
germ is not zero, is closed. -/
theorem isClosed_germSupport (F : RationalSheaf Y) (s : GlobalSections F) :
    IsClosed (germSupport F s) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨V, hxV, hV⟩ := (notMem_germSupport_iff F s x).1 hx
  exact ⟨V, fun y hy => (notMem_germSupport_iff F s y).2 ⟨V, hy, hV⟩, V.isOpen, hxV⟩

/-- A global section of a rational sheaf belongs to the space of sections with compact support
exactly when its support, that is, the set of points at which its germ is not zero, is compact. -/
theorem mem_compactSections_iff (F : RationalSheaf Y) (s : GlobalSections F) :
    s ∈ compactSections F ↔ IsCompact (germSupport F s) := by
  change IsCompact (closure (germSupport F s)) ↔ _
  rw [(isClosed_germSupport F s).closure_eq]

private theorem app_injective_of_mono {F G : RationalSheaf Y} (a : F ⟶ G) [Mono a]
    (U : (Opens Y)ᵒᵖ) : Function.Injective (a.hom.app U).hom := by
  have : Mono ((sheafToPresheaf _ _).map a) := inferInstance
  have : Mono (a.hom.app U) := inferInstanceAs (Mono (((sheafToPresheaf _ _).map a).app U))
  exact (ModuleCat.mono_iff_injective _).1 this

private theorem germSupport_of_mono {F G : RationalSheaf Y} (a : F ⟶ G) [Mono a]
    (s : GlobalSections F) : germSupport G ((a.hom.app (op ⊤)).hom s) = germSupport F s := by
  ext x
  rw [← not_iff_not, notMem_germSupport_iff, notMem_germSupport_iff]
  refine exists_congr fun V => and_congr_right fun _ => ?_
  have h := ConcreteCategory.congr_hom (a.hom.naturality (homOfLE (le_top : V ≤ ⊤)).op) s
  constructor
  · intro hV
    apply app_injective_of_mono a (op V)
    exact (h.trans hV).trans (map_zero _).symm
  · intro hV
    refine h.symm.trans ?_
    exact (congrArg (a.hom.app (op V)).hom hV).trans (map_zero (a.hom.app (op V)).hom)

/-- The functor of sections with compact support is left exact. -/
instance sections_preservesFiniteLimits (Y : TopCat.{0}) : PreservesFiniteLimits (sections Y) := by
  refine ((Functor.preservesFiniteLimits_tfae (sections Y)).out 1 4).1 ?_
  intro S hS
  have hf : Mono S.f := hS.mono_f
  constructor
  · rw [ShortComplex.moduleCat_exact_iff]
    intro s hs
    have hex : ((S.map (sheafToPresheaf _ _)).map ((evaluation _ _).obj (op ⊤))).Exact :=
      (hS.exact.map_of_mono_of_preservesKernel (sheafToPresheaf _ _) hf
        inferInstance).map_of_mono_of_preservesKernel _
        (inferInstanceAs (Mono ((sheafToPresheaf _ _).map S.f))) inferInstance
    rw [ShortComplex.moduleCat_exact_iff] at hex
    obtain ⟨r, hr⟩ := hex s.1 (congrArg Subtype.val hs)
    refine ⟨⟨r, ?_⟩, Subtype.ext hr⟩
    rw [mem_compactSections_iff, ← germSupport_of_mono S.f]
    have : germSupport S.X₂ ((S.f.hom.app (op ⊤)).hom r) = germSupport S.X₂ s.1 :=
      congrArg _ hr
    rw [this, ← mem_compactSections_iff]
    exact s.2
  · rw [ModuleCat.mono_iff_injective]
    intro s t h
    exact Subtype.ext (app_injective_of_mono S.f (op ⊤) (congrArg Subtype.val h))

/-! ### Direct image along a closed embedding -/

section ClosedEmbedding

variable (f : Y ⟶ Y')

/-- The direct image functor on rational sheaves along a continuous map. -/
abbrev directImage : RationalSheaf Y ⥤ RationalSheaf Y' :=
  TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) f

/-- A global section of `F`, as a global section of the direct image `f_* F`. -/
def toDirectImage (F : RationalSheaf Y) :
    GlobalSections F →ₗ[ℚ] GlobalSections ((directImage f).obj F) where
  toFun s := s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A global section of the direct image `f_* F`, as a global section of `F`. -/
def ofDirectImage (F : RationalSheaf Y) :
    GlobalSections ((directImage f).obj F) →ₗ[ℚ] GlobalSections F where
  toFun s := s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {f} (hf : IsClosedEmbedding f)

include hf in
/-- For a closed embedding `f`, the support of a global section of `F`, regarded as a global section
of the direct image `f_* F`, is the image under `f` of its support as a section of `F`. -/
theorem germSupport_directImage (F : RationalSheaf Y) (s : GlobalSections F) :
    germSupport ((directImage f).obj F) (toDirectImage f F s) = f '' germSupport F s := by
  ext z
  rw [← not_iff_not, notMem_germSupport_iff]
  constructor
  · rintro ⟨V, hzV, hV⟩ ⟨y, hy, rfl⟩
    exact (notMem_germSupport_iff F s y).2 ⟨(Opens.map f).obj V, hzV, hV⟩ hy
  · intro hz
    by_cases h : z ∈ Set.range f
    · obtain ⟨y, rfl⟩ := h
      have hy : y ∉ germSupport F s := fun hy => hz ⟨y, hy, rfl⟩
      obtain ⟨W, hyW, hW⟩ := (notMem_germSupport_iff F s y).1 hy
      obtain ⟨V, hVo, hVW⟩ := hf.isInducing.isOpen_iff.1 W.isOpen
      have hle : (Opens.map f).obj ⟨V, hVo⟩ ≤ W := fun a ha => by
        have : a ∈ f ⁻¹' V := ha
        rw [hVW] at this
        exact this
      refine ⟨⟨V, hVo⟩, ?_, ?_⟩
      · have : y ∈ f ⁻¹' V := by rw [hVW]; exact hyW
        exact this
      · have h₁ := congrArg (F.obj.map (homOfLE hle).op) hW
        rw [map_zero, ← ConcreteCategory.comp_apply, ← F.obj.map_comp] at h₁
        exact h₁
    · let V : Opens Y' := ⟨(Set.range f)ᶜ, hf.isClosed_range.isOpen_compl⟩
      refine ⟨V, h, ?_⟩
      have hV : (Opens.map f).obj V = ⊥ := by
        ext a
        simp [V]
      have : IsZero (F.obj.obj (op ((Opens.map f).obj V))) :=
        (F.isTerminalOfEqEmpty hV).isZero
      have := ModuleCat.subsingleton_of_isZero this
      exact Subsingleton.elim (α := F.obj.obj (op ((Opens.map f).obj V))) _ _

/-- For a closed embedding `f`, the sections with compact support of `F` are those of `f_* F`. -/
def sectionsDirectImageEquiv (F : RationalSheaf Y) :
    compactSections F ≃ₗ[ℚ] compactSections ((directImage f).obj F) where
  toFun s := ⟨toDirectImage f F s.1, by
    rw [mem_compactSections_iff, germSupport_directImage hf, ← hf.isInducing.isCompact_iff]
    exact (mem_compactSections_iff F s.1).1 s.2⟩
  invFun s := ⟨ofDirectImage f F s.1, by
    have h : IsCompact (germSupport ((directImage f).obj F)
      (toDirectImage f F (ofDirectImage f F s.1))) := (mem_compactSections_iff _ _).1 s.2
    rw [germSupport_directImage hf, ← hf.isInducing.isCompact_iff] at h
    exact (mem_compactSections_iff F _).2 h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- For a closed embedding `f`, the functor of sections with compact support is isomorphic to its
composition with the direct image along `f`. -/
def sectionsDirectImageIso : sections Y ≅ directImage f ⋙ sections Y' :=
  NatIso.ofComponents (fun F => LinearEquiv.toModuleIso
    (X₁ := compactSections F) (X₂ := compactSections ((directImage f).obj F))
    (sectionsDirectImageEquiv hf F)) (fun {F G} a => by
      apply ModuleCat.hom_ext
      ext s
      rfl)

include hf in
/-- Direct image along a closed embedding maps short exact sequences of rational sheaves to short
exact sequences. This is the exactness form of `BettiKunneth.pf_preservesFiniteColimits`. -/
theorem directImage_shortExact (S : ShortComplex (RationalSheaf Y)) (hS : S.ShortExact) :
    (S.map (directImage f)).ShortExact := by
  have : PreservesFiniteColimits (directImage f) := BettiKunneth.pf_preservesFiniteColimits f hf
  exact hS.map_of_exact (directImage f)

/-- Direct image along a continuous map preserves injective rational sheaves. -/
instance directImage_preservesInjectiveObjects (f : Y ⟶ Y') :
    (directImage f).PreservesInjectiveObjects :=
  have : PreservesFiniteLimits (TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) f) :=
    ConstructibleComplexes.pullback_preservesFiniteLimits ℚ f
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℚ) f)

end ClosedEmbedding

end MathlibExt.AlgebraicGeometry.GeometricVerdierDuality
