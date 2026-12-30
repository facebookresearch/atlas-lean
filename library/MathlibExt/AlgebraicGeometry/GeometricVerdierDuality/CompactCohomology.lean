/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GeometricVerdierDuality.CompactSections
public import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.Precomposition
public import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.RightDerivedPlus

import Mathlib.Topology.Sheaves.LocallySurjective

/-!
# Cohomology with compact supports as a δ-functor

## Main definitions

* `Hc Y n`: cohomology with compact supports of rational sheaves on `Y` in degree `n`, defined as
  the term of degree `n` of the δ-functor `compactDelta Y` of the right derived functor of the
  sections with compact support.
* `hcDirect`: the comparison of the cohomology with compact supports of `F` and of `f_* F`, for a
  closed embedding `f`.

## Main results

* `exists_compact_forall_map_eq_zero`: every class with compact supports vanishes near infinity.
* `exists_open_forall_map_eq_zero`: every class of positive degree is locally trivial.
* `hcDirect_isIso`, `hcDirect_naturality`, `hcDirect_comp`: invariance under direct image along
  closed embeddings, naturally in the sheaf and compatibly with composition.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology

namespace MathlibExt.AlgebraicGeometry.GeometricVerdierDuality

open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.CompactSupportBetti

attribute [local instance] HasDerivedCategory.standard

/-- Cohomology with compact supports as a δ-functor on rational sheaves: the δ-functor of the right
derived functor of the sections with compact support. -/
irreducible_def compactDelta (Y : TopCat.{0}) :
    CohomologicalDeltaFunctor (RationalSheaf Y) (ModuleCat.{0} ℚ) :=
  Functor.derivedDeltaFunctor (sections Y)

/-- Cohomology with compact supports of rational sheaves on `Y` in degree `n`. -/
abbrev Hc (Y : TopCat.{0}) (n : ℕ) : RationalSheaf Y ⥤ ModuleCat.{0} ℚ := (compactDelta Y).T n

/-- Cohomology with compact supports in degree `n` is the functor `F ↦ H⁰(RΓ_c(F[n]))`. -/
def hcIsoDerivedH (Y : TopCat.{0}) (n : ℕ) : Hc Y n ≅ Functor.derivedH (sections Y) n :=
  (CohomologicalDeltaFunctor.evaluation _ _ n).mapIso (eqToIso (compactDelta_def Y))

/-- The cohomology with compact supports of a rational sheaf `F` in degree `n` is isomorphic to the
value at `F` of the `n`-th right derived functor of the functor of sections with compact
support. -/
def hcIsoRightDerived (Y : TopCat.{0}) (n : ℕ) (F : RationalSheaf Y) :
    (Hc Y n).obj F ≅ ((sections Y).rightDerived n).obj F :=
  (hcIsoDerivedH Y n).app F ≪≫ Functor.derivedHIsoRightDerived (sections Y) n F

/-- In degree `n + 1`, cohomology with compact supports is an effaceable functor on the rational
sheaves on `Y`: every rational sheaf has a monomorphism to a rational sheaf which induces zero on
`H_cⁿ⁺¹`. -/
theorem compactDelta_isEffaceable (Y : TopCat.{0}) (n : ℕ) :
    ((compactDelta Y).T (n + 1)).IsEffaceable := by
  rw [compactDelta_def]
  exact Functor.derivedDeltaFunctor_isEffaceable (sections Y) n

private theorem isZero_Hc_succ_of_injective {Y : TopCat.{0}} (n : ℕ) (I : RationalSheaf Y)
    [Injective I] : IsZero ((Hc Y (n + 1)).obj I) :=
  (Functor.isZero_derivedH_succ_of_injective (sections Y) n I).of_iso
    ((hcIsoDerivedH Y (n + 1)).app I)

/-- Cohomology with compact supports in degree zero is the functor of sections with compact
support. -/
irreducible_def hcZeroIso (Y : TopCat.{0}) : Hc Y 0 ≅ sections Y :=
  hcIsoDerivedH Y 0 ≪≫ Functor.derivedDeltaFunctorZeroIso (sections Y)

variable {Y Y' : TopCat.{0}}

/-- The connecting morphism of a short exact sequence in cohomology with compact supports. -/
abbrev hcδ (n : ℕ) (S : ShortComplex.ShortExactSequences (RationalSheaf Y)) :
    (Hc Y n).obj S.obj.X₃ ⟶ (Hc Y (n + 1)).obj S.obj.X₁ :=
  ((compactDelta Y).connecting n).app S

/-- The connecting morphism `H_cⁿ(Y, X₃) ⟶ H_cⁿ⁺¹(Y, X₁)` of a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of rational sheaves is natural in the short exact sequence. -/
theorem hcδ_naturality (n : ℕ) {S S' : ShortComplex.ShortExactSequences (RationalSheaf Y)}
    (φ : S ⟶ S') :
    (Hc Y n).map φ.hom.τ₃ ≫ hcδ n S' = hcδ n S ≫ (Hc Y (n + 1)).map φ.hom.τ₁ :=
  ((compactDelta Y).connecting n).naturality φ

/-! ### Elementwise exactness -/

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence of rational sheaves on `Y`. A class in
`H_cⁿ(Y, X₂)` with image zero in `H_cⁿ(Y, X₃)` is the image of a class in `H_cⁿ(Y, X₁)`. -/
theorem hc_exact₂ (n : ℕ) (S : ShortComplex.ShortExactSequences (RationalSheaf Y))
    (y : (Hc Y n).obj S.obj.X₂) (hy : (Hc Y n).map S.obj.g y = 0) :
    ∃ x : (Hc Y n).obj S.obj.X₁, (Hc Y n).map S.obj.f x = y := by
  obtain ⟨w, hw⟩ := (compactDelta Y).exactMiddle n S
  exact (ShortComplex.moduleCat_exact_iff _).1 hw y hy

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence of rational sheaves on `Y`. A class in
`H_cⁿ(Y, X₃)` which the connecting morphism maps to zero is the image of a class in `H_cⁿ(Y, X₂)`.
-/
theorem hc_exact₃ (n : ℕ) (S : ShortComplex.ShortExactSequences (RationalSheaf Y))
    (z : (Hc Y n).obj S.obj.X₃) (hz : hcδ n S z = 0) :
    ∃ y : (Hc Y n).obj S.obj.X₂, (Hc Y n).map S.obj.g y = z := by
  obtain ⟨w, hw⟩ := (compactDelta Y).exactRight n S
  exact (ShortComplex.moduleCat_exact_iff _).1 hw z hz

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence of rational sheaves on `Y`. A class in
`H_cⁿ⁺¹(Y, X₁)` with image zero in `H_cⁿ⁺¹(Y, X₂)` is the image of a class in `H_cⁿ(Y, X₃)` under
the connecting morphism. -/
theorem hc_exact₁ (n : ℕ) (S : ShortComplex.ShortExactSequences (RationalSheaf Y))
    (x : (Hc Y (n + 1)).obj S.obj.X₁) (hx : (Hc Y (n + 1)).map S.obj.f x = 0) :
    ∃ z : (Hc Y n).obj S.obj.X₃, hcδ n S z = x := by
  obtain ⟨w, hw⟩ := (compactDelta Y).exactLeft n S
  exact (ShortComplex.moduleCat_exact_iff _).1 hw x hx

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence of rational sheaves on `Y`. The connecting
morphism maps the image in `H_cⁿ(Y, X₃)` of every class in `H_cⁿ(Y, X₂)` to zero. -/
theorem hcδ_map_g (n : ℕ) (S : ShortComplex.ShortExactSequences (RationalSheaf Y))
    (y : (Hc Y n).obj S.obj.X₂) : hcδ n S ((Hc Y n).map S.obj.g y) = 0 := by
  obtain ⟨w, hw⟩ := (compactDelta Y).exactRight n S
  exact ConcreteCategory.congr_hom w y

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence of rational sheaves on `Y`. The image in
`H_cⁿ(Y, X₂)` of every class in `H_cⁿ(Y, X₁)` has image zero in `H_cⁿ(Y, X₃)`. -/
theorem hc_map_f_map_g (n : ℕ) (S : ShortComplex.ShortExactSequences (RationalSheaf Y))
    (x : (Hc Y n).obj S.obj.X₁) : (Hc Y n).map S.obj.g ((Hc Y n).map S.obj.f x) = 0 := by
  obtain ⟨w, hw⟩ := (compactDelta Y).exactMiddle n S
  exact ConcreteCategory.congr_hom w x

/-! ### Extending morphisms to injective presentations -/

/-- The short exact sequence `0 ⟶ X ⟶ I ⟶ I / X ⟶ 0` given by the chosen embedding of `X` in an
injective object `I`. -/
def injectiveSequence {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C] (X : C) :
    ShortComplex.ShortExactSequences C :=
  ⟨ShortComplex.mk (Injective.ι X) (cokernel.π (Injective.ι X)) (cokernel.condition _),
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
      mono_f := inferInstanceAs (Mono (Injective.ι X))
      epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι X))) }⟩

private instance injectiveSequence_injective {C : Type*} [Category* C] [Abelian C]
    [EnoughInjectives C] (X : C) : Injective (injectiveSequence X).obj.X₂ :=
  inferInstanceAs (Injective (Injective.under X))

private theorem exists_extension {C : Type*} [Category* C] [Abelian C]
    (S S' : ShortComplex.ShortExactSequences C) [Injective S'.obj.X₂]
    (a : S.obj.X₁ ⟶ S'.obj.X₁) : ∃ φ : S ⟶ S', φ.hom.τ₁ = a := by
  have := S.property.mono_f
  have := S.property.epi_g
  let b : S.obj.X₂ ⟶ S'.obj.X₂ := Injective.factorThru (a ≫ S'.obj.f) S.obj.f
  have hb : S.obj.f ≫ b = a ≫ S'.obj.f := Injective.comp_factorThru _ _
  have hz : S.obj.f ≫ b ≫ S'.obj.g = 0 := by
    rw [← Category.assoc, hb, Category.assoc, S'.obj.zero, comp_zero]
  let c : S.obj.X₃ ⟶ S'.obj.X₃ := S.property.exact.desc (b ≫ S'.obj.g) hz
  have hc : S.obj.g ≫ c = b ≫ S'.obj.g := S.property.exact.g_desc _ hz
  exact ⟨ObjectProperty.homMk { τ₁ := a, τ₂ := b, τ₃ := c, comm₁₂ := hb.symm, comm₂₃ := hc.symm },
    rfl⟩

/-- The direct image of a short exact sequence of rational sheaves along a closed embedding. -/
def directImageSequence {f : Y ⟶ Y'} (hf : IsClosedEmbedding f)
    (S : ShortComplex.ShortExactSequences (RationalSheaf Y)) :
    ShortComplex.ShortExactSequences (RationalSheaf Y') :=
  ⟨S.obj.map (directImage f), directImage_shortExact hf S.obj S.property⟩

private instance directImageSequence_injective {f : Y ⟶ Y'} (hf : IsClosedEmbedding f)
    (S : ShortComplex.ShortExactSequences (RationalSheaf Y)) [Injective S.obj.X₂] :
    Injective (directImageSequence hf S).obj.X₂ :=
  inferInstanceAs (Injective ((directImage f).obj S.obj.X₂))

/-! ### Classes become trivial on small closed subsets and near infinity -/

private theorem hcδ_surjective_of_injective (n : ℕ)
    (S : ShortComplex.ShortExactSequences (RationalSheaf Y))
    [Injective S.obj.X₂] (x : (Hc Y (n + 1)).obj S.obj.X₁) :
    ∃ z : (Hc Y n).obj S.obj.X₃, hcδ n S z = x :=
  hc_exact₁ n S x (by
    have := ModuleCat.subsingleton_of_isZero (isZero_Hc_succ_of_injective n S.obj.X₂)
    exact Subsingleton.elim _ _)

private theorem hc_map_δ_eq_zero {C : TopCat.{0}} {i : C ⟶ Y} (hi : IsClosedEmbedding i) (n : ℕ)
    {F : RationalSheaf Y} (β : (Hc Y n).obj (injectiveSequence F).obj.X₃)
    (hβ : ∀ (G : RationalSheaf C) (a : (injectiveSequence F).obj.X₃ ⟶ (directImage i).obj G),
      (Hc Y n).map a β = 0) (G : RationalSheaf C) (a : F ⟶ (directImage i).obj G) :
    (Hc Y (n + 1)).map a (hcδ n (injectiveSequence F) β) = 0 := by
  obtain ⟨φ, rfl⟩ := exists_extension (injectiveSequence F)
    (directImageSequence hi (injectiveSequence G)) a
  have h := ConcreteCategory.congr_hom (hcδ_naturality n φ) β
  refine Eq.trans h.symm ?_
  have h₂ := hβ (injectiveSequence G).obj.X₃ φ.hom.τ₃
  exact (congrArg (hcδ n (directImageSequence hi (injectiveSequence G))) h₂).trans (map_zero _)

/-- The section with compact support attached to a class of degree zero. -/
def hcZeroSection {F : RationalSheaf Y} (α : (Hc Y 0).obj F) : compactSections F :=
  (hcZeroIso Y).hom.app F α

/-- A class of degree zero in the cohomology with compact supports of a rational sheaf is determined
by the section with compact support attached to it. -/
theorem hcZeroSection_injective {F : RationalSheaf Y} :
    Function.Injective (hcZeroSection (F := F)) :=
  ((ConcreteCategory.isIso_iff_bijective ((hcZeroIso Y).hom.app F)).1 inferInstance).1

/-- Every section with compact support of a rational sheaf is attached to a class of degree zero in
the cohomology with compact supports of the sheaf. -/
theorem hcZeroSection_surjective {F : RationalSheaf Y} :
    Function.Surjective (hcZeroSection (F := F)) :=
  ((ConcreteCategory.isIso_iff_bijective ((hcZeroIso Y).hom.app F)).1 inferInstance).2

/-- For a morphism `a : F ⟶ G` of rational sheaves and a class `α` of degree zero in the cohomology
with compact supports of `F`, the section with compact support attached to the image of `α` under
`a` is the image under `a` of the one attached to `α`. -/
theorem hcZeroSection_map {F G : RationalSheaf Y} (a : F ⟶ G) (α : (Hc Y 0).obj F) :
    hcZeroSection ((Hc Y 0).map a α) = compactSectionsMap a (hcZeroSection α) :=
  ConcreteCategory.congr_hom ((hcZeroIso Y).hom.naturality a) α

private theorem hcZeroSection_zero {F : RationalSheaf Y} : hcZeroSection (0 : (Hc Y 0).obj F) = 0 :=
  map_zero ((hcZeroIso Y).hom.app F).hom

private theorem map_eq_zero_of_disjoint (F : RationalSheaf Y) (s : GlobalSections F) (V : Opens Y)
    (hV : ∀ x ∈ V, x ∉ germSupport F s) : F.obj.map (homOfLE (le_top : V ≤ ⊤)).op s = 0 := by
  apply TopCat.Presheaf.section_ext F V
  intro x hx
  have h := hV x hx
  rw [map_zero]
  refine (TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE (le_top : V ≤ ⊤)) x hx s).trans ?_
  by_contra h'
  exact h h'

private theorem directImage_eq_zero {C : TopCat.{0}} {i : C ⟶ Y} (G : RationalSheaf C) (V : Opens Y)
    (hV : ∀ c, i c ∈ V) (s : GlobalSections ((directImage i).obj G))
    (hs : ((directImage i).obj G).obj.map (homOfLE (le_top : V ≤ ⊤)).op s = 0) : s = 0 := by
  have hle : (⊤ : Opens C) ≤ (Opens.map i).obj V := fun c _ => hV c
  have h₁ := congrArg (G.obj.map (homOfLE hle).op) hs
  have h₂ : G.obj.map (homOfLE hle).op
      (((directImage i).obj G).obj.map (homOfLE (le_top : V ≤ ⊤)).op s) = s := by
    refine (ConcreteCategory.congr_hom (G.obj.map_comp
      ((Opens.map i).map (homOfLE (le_top : V ≤ ⊤))).op (homOfLE hle).op) s).symm.trans ?_
    exact ConcreteCategory.congr_hom (G.obj.map_id (op ⊤)) s
  rw [← h₂]
  exact h₁.trans (map_zero _)

private theorem directImage_ext {C : TopCat.{0}} {i : C ⟶ Y} (G : RationalSheaf C) (V : Opens Y)
    (hV : ∀ c, i c ∈ V) (s t : GlobalSections ((directImage i).obj G))
    (hs : ((directImage i).obj G).obj.map (homOfLE (le_top : V ≤ ⊤)).op s =
      ((directImage i).obj G).obj.map (homOfLE (le_top : V ≤ ⊤)).op t) : s = t := by
  rw [← sub_eq_zero]
  apply directImage_eq_zero G V hV
  exact (map_sub (((directImage i).obj G).obj.map (homOfLE (le_top : V ≤ ⊤)).op).hom s t).trans
    (sub_eq_zero.2 hs)

private theorem exists_directImage_extension {C : TopCat.{0}} {i : C ⟶ Y} (G : RationalSheaf C)
    (V : Opens Y) (hV : ∀ c, i c ∈ V) (e : ((directImage i).obj G).obj.obj (op V)) :
    ∃ s : GlobalSections ((directImage i).obj G),
      ((directImage i).obj G).obj.map (homOfLE (le_top : V ≤ ⊤)).op s = e := by
  have hle : (⊤ : Opens C) ≤ (Opens.map i).obj V := fun c _ => hV c
  let e' : G.obj.obj (op ((Opens.map i).obj V)) := e
  refine ⟨toDirectImage i G (G.obj.map (homOfLE hle).op e'), ?_⟩
  refine (ConcreteCategory.congr_hom (G.obj.map_comp (homOfLE hle).op
    ((Opens.map i).map (homOfLE (le_top : V ≤ ⊤))).op) e').symm.trans ?_
  exact ConcreteCategory.congr_hom (G.obj.map_id (op ((Opens.map i).obj V))) e'

private theorem mem_compactSections_directImage {C : TopCat.{0}} [CompactSpace C] {i : C ⟶ Y}
    (hi : IsClosedEmbedding i) (G : RationalSheaf C)
    (s : GlobalSections ((directImage i).obj G)) : s ∈ compactSections ((directImage i).obj G) := by
  rw [mem_compactSections_iff]
  have h : germSupport ((directImage i).obj G) (toDirectImage i G (ofDirectImage i G s)) =
      i '' germSupport G (ofDirectImage i G s) := germSupport_directImage hi G _
  have h' : IsCompact (i '' germSupport G (ofDirectImage i G s)) :=
    (isClosed_germSupport G _).isCompact.image i.hom.continuous
  rw [← h] at h'
  exact h'

/-- A class with compact supports is trivial near infinity: there is a closed compact set `Q` such
that, for every closed embedding `i` whose range is disjoint from `Q`, all morphisms `F ⟶ i_* G`
map the class to zero. -/
theorem exists_compact_forall_map_eq_zero (n : ℕ) {F : RationalSheaf Y} (α : (Hc Y n).obj F) :
    ∃ Q : Set Y, IsCompact Q ∧ IsClosed Q ∧ ∀ (C : TopCat.{0}) (i : C ⟶ Y),
      IsClosedEmbedding i → (∀ c, i c ∉ Q) → ∀ (G : RationalSheaf C)
        (a : F ⟶ (directImage i).obj G), (Hc Y n).map a α = 0 := by
  induction n generalizing F with
  | zero =>
    refine ⟨germSupport F (hcZeroSection α).1, (mem_compactSections_iff _ _).1 (hcZeroSection α).2,
      isClosed_germSupport _ _, fun C i hi hQ G a => ?_⟩
    apply hcZeroSection_injective
    rw [hcZeroSection_map, hcZeroSection_zero]
    apply Subtype.ext
    let V : Opens Y := ⟨(germSupport F (hcZeroSection α).1)ᶜ,
      (isClosed_germSupport _ _).isOpen_compl⟩
    refine directImage_eq_zero G V hQ _ ?_
    have h := ConcreteCategory.congr_hom (a.hom.naturality (homOfLE (le_top : V ≤ ⊤)).op)
      (hcZeroSection α).1
    refine h.symm.trans ?_
    exact (congrArg (a.hom.app (op V)).hom (map_eq_zero_of_disjoint F _ V fun x hx => hx)).trans
      (map_zero (a.hom.app (op V)).hom)
  | succ n ih =>
    obtain ⟨β, rfl⟩ := hcδ_surjective_of_injective n (injectiveSequence F) α
    obtain ⟨Q, hQ, hQc, h⟩ := ih β
    exact ⟨Q, hQ, hQc, fun C i hi hiQ G a =>
      hc_map_δ_eq_zero hi n β (fun G' a' => h C i hi hiQ G' a') G a⟩

/-- A class of positive degree is locally trivial: every point has an open neighbourhood `V` such
that, for every closed embedding `i` of a compact space with range in `V`, all morphisms
`F ⟶ i_* G` map the class to zero. -/
theorem exists_open_forall_map_eq_zero (n : ℕ) {F : RationalSheaf Y} (α : (Hc Y (n + 1)).obj F)
    (x : Y) : ∃ V : Opens Y, x ∈ V ∧ ∀ (C : TopCat.{0}) [CompactSpace C] (i : C ⟶ Y),
      IsClosedEmbedding i → (∀ c, i c ∈ V) → ∀ (G : RationalSheaf C)
        (a : F ⟶ (directImage i).obj G), (Hc Y (n + 1)).map a α = 0 := by
  induction n generalizing F with
  | zero =>
    obtain ⟨β, rfl⟩ := hcδ_surjective_of_injective 0 (injectiveSequence F) α
    have hg : Epi (injectiveSequence F).obj.g := (injectiveSequence F).property.epi_g
    have hs : Sheaf.IsLocallySurjective (injectiveSequence F).obj.g :=
      (Sheaf.isLocallySurjective_iff_epi' (ModuleCat.{0} ℚ) _).2 hg
    obtain ⟨V, _, ⟨e, he⟩, hxV⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).1 hs ⊤
      (hcZeroSection β).1 x trivial
    refine ⟨V, hxV, fun C _ i hi hiV G a => ?_⟩
    obtain ⟨φ, rfl⟩ := exists_extension (injectiveSequence F)
      (directImageSequence hi (injectiveSequence G)) a
    let S' := directImageSequence hi (injectiveSequence G)
    obtain ⟨s, hs⟩ := exists_directImage_extension (i := i) (injectiveSequence G).obj.X₂ V hiV
      ((φ.hom.τ₂.hom.app (op V)).hom e)
    obtain ⟨γ, hγ⟩ := hcZeroSection_surjective (F := S'.obj.X₂)
      ⟨s, mem_compactSections_directImage hi _ s⟩
    have key : (Hc Y 0).map S'.obj.g γ = (Hc Y 0).map φ.hom.τ₃ β := by
      apply hcZeroSection_injective
      rw [hcZeroSection_map, hcZeroSection_map, hγ]
      apply Subtype.ext
      refine directImage_ext (i := i) (injectiveSequence G).obj.X₃ V hiV _ _ ?_
      have h₁ := ConcreteCategory.congr_hom (S'.obj.g.hom.naturality
        (homOfLE (le_top : V ≤ ⊤)).op) s
      have h₂ := ConcreteCategory.congr_hom (φ.hom.τ₃.hom.naturality
        (homOfLE (le_top : V ≤ ⊤)).op) (hcZeroSection β).1
      have h₃ := ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app (op V)) φ.hom.comm₂₃) e
      refine h₁.symm.trans (Eq.trans ?_ h₂)
      refine (congrArg (S'.obj.g.hom.app (op V)).hom hs).trans (h₃.trans ?_)
      exact congrArg (φ.hom.τ₃.hom.app (op V)).hom he
    have h := ConcreteCategory.congr_hom (hcδ_naturality 0 φ) β
    refine Eq.trans h.symm ?_
    refine (congrArg (hcδ 0 S') key.symm).trans ?_
    exact hcδ_map_g 0 S' γ
  | succ n ih =>
    obtain ⟨β, rfl⟩ := hcδ_surjective_of_injective (n + 1) (injectiveSequence F) α
    obtain ⟨V, hxV, h⟩ := ih β
    exact ⟨V, hxV, fun C _ i hi hiV G a =>
      hc_map_δ_eq_zero hi (n + 1) β (fun G' a' => h C i hi hiV G' a') G a⟩

/-! ### Invariance under closed embeddings -/

/-- The δ-functor `F ↦ H_cⁿ(Y', f_* F)` of a closed embedding `f`. -/
def directImageDelta {f : Y ⟶ Y'} (hf : IsClosedEmbedding f) :
    CohomologicalDeltaFunctor (RationalSheaf Y) (ModuleCat.{0} ℚ) :=
  CohomologicalDeltaFunctor.precompose (directImage f) (directImage_shortExact hf)
    (compactDelta Y')

/-- For a closed embedding `f`, the functor `F ↦ H_cⁿ⁺¹(Y', f_* F)` on the rational sheaves on `Y`
is effaceable: every rational sheaf has a monomorphism to a rational sheaf which this functor maps
to zero. -/
theorem directImageDelta_isEffaceable {f : Y ⟶ Y'} (hf : IsClosedEmbedding f) (n : ℕ) :
    ((directImageDelta hf).T (n + 1)).IsEffaceable :=
  Functor.isEffaceable_of_isZero_obj_injective _ fun I _ =>
    isZero_Hc_succ_of_injective n ((directImage f).obj I)

/-- For a closed embedding `f`, the δ-functors `F ↦ H_cⁿ(Y, F)` and `F ↦ H_cⁿ(Y', f_* F)` are
isomorphic. -/
irreducible_def closedDeltaIso {f : Y ⟶ Y'} (hf : IsClosedEmbedding f) :
    compactDelta Y ≅ directImageDelta hf :=
  CohomologicalDeltaFunctor.isoOfZeroIso _ _ _ _
    (CohomologicalDeltaFunctor.isUniversal_of_effaceable _ (compactDelta_isEffaceable Y))
    (CohomologicalDeltaFunctor.isUniversal_of_effaceable _ (directImageDelta_isEffaceable hf))
    (hcZeroIso Y ≪≫ sectionsDirectImageIso hf ≪≫
      Functor.isoWhiskerLeft (directImage f) (hcZeroIso Y').symm)

/-- The comparison `H_cⁿ(Y, F) ⟶ H_cⁿ(Y', f_* F)` for a closed embedding `f`. -/
def hcDirect {f : Y ⟶ Y'} (hf : IsClosedEmbedding f) (n : ℕ) (F : RationalSheaf Y) :
    (Hc Y n).obj F ⟶ (Hc Y' n).obj ((directImage f).obj F) :=
  (CohomologicalDeltaFunctor.Hom.app (closedDeltaIso hf).hom n).app F

/-- For a closed embedding `f`, the comparison `H_cⁿ(Y, F) ⟶ H_cⁿ(Y', f_* F)` is an isomorphism. -/
theorem hcDirect_isIso {f : Y ⟶ Y'} (hf : IsClosedEmbedding f) (n : ℕ) (F : RationalSheaf Y) :
    IsIso (hcDirect hf n F) :=
  inferInstanceAs (IsIso (((CohomologicalDeltaFunctor.evaluation _ _ n).map
    (closedDeltaIso hf).hom).app F))

/-- For a closed embedding `f`, the comparison `H_cⁿ(Y, F) ⟶ H_cⁿ(Y', f_* F)` is natural in the
rational sheaf `F`. -/
theorem hcDirect_naturality {f : Y ⟶ Y'} (hf : IsClosedEmbedding f) (n : ℕ)
    {F G : RationalSheaf Y} (a : F ⟶ G) :
    (Hc Y n).map a ≫ hcDirect hf n G = hcDirect hf n F ≫ (Hc Y' n).map ((directImage f).map a) :=
  (CohomologicalDeltaFunctor.Hom.app (closedDeltaIso hf).hom n).naturality a

/-- The comparison `Γ_c(Y, F) ⟶ Γ_c(Y', f_* F)` for a closed embedding `f`. -/
def sectionsDirect {f : Y ⟶ Y'} (hf : IsClosedEmbedding f) (F : RationalSheaf Y) :
    (sections Y).obj F ⟶ (sections Y').obj ((directImage f).obj F) :=
  (sectionsDirectImageIso hf).hom.app F

private theorem hcDirect_zero {f : Y ⟶ Y'} (hf : IsClosedEmbedding f) (F : RationalSheaf Y) :
    hcDirect hf 0 F = (hcZeroIso Y).hom.app F ≫ sectionsDirect hf F ≫
      (hcZeroIso Y').inv.app ((directImage f).obj F) := by
  unfold hcDirect
  rw [closedDeltaIso_def]
  exact congrArg (fun k : (compactDelta Y).T 0 ⟶ (directImageDelta hf).T 0 => k.app F)
    (CohomologicalDeltaFunctor.isoOfZeroIso_hom_app_zero _ _ _ _ _ _ _)

private theorem hcDirect_δ {f : Y ⟶ Y'} (hf : IsClosedEmbedding f) (n : ℕ)
    (S : ShortComplex.ShortExactSequences (RationalSheaf Y)) :
    hcδ n S ≫ hcDirect hf (n + 1) S.obj.X₁ =
      hcDirect hf n S.obj.X₃ ≫ hcδ n (directImageSequence hf S) :=
  DeltaFunctor.System.comm (closedDeltaIso hf).hom.hom n S

/-- Two morphisms of δ-functors out of cohomology with compact supports agree if they agree in
degree zero. -/
private theorem compactDelta_hom_ext
    {T : CohomologicalDeltaFunctor (RationalSheaf Y) (ModuleCat.{0} ℚ)} (φ ψ : compactDelta Y ⟶ T)
    (h : CohomologicalDeltaFunctor.Hom.app φ 0 = CohomologicalDeltaFunctor.Hom.app ψ 0) :
    φ = ψ :=
  (CohomologicalDeltaFunctor.extendOfEffaceable_unique _ _ (compactDelta_isEffaceable Y) _ φ
    rfl).trans (CohomologicalDeltaFunctor.extendOfEffaceable_unique _ _
      (compactDelta_isEffaceable Y) _ ψ h.symm).symm

variable {Y'' : TopCat.{0}}

/-- For closed embeddings `f` and `g`, the comparison `H_cⁿ(Y, F) ⟶ H_cⁿ(Y'', (g ∘ f)_* F)` is the
composition of the comparisons for `f` and `g`. -/
theorem hcDirect_comp {f : Y ⟶ Y'} (hf : IsClosedEmbedding f) {g : Y' ⟶ Y''}
    (hg : IsClosedEmbedding g) (hfg : IsClosedEmbedding (f ≫ g)) (n : ℕ) (F : RationalSheaf Y) :
    hcDirect hfg n F = hcDirect hf n F ≫ hcDirect hg n ((directImage f).obj F) := by
  let ψ : compactDelta Y ⟶ directImageDelta hfg :=
    CohomologicalDeltaFunctor.homMk _ _
      (fun n =>
        { app F := hcDirect hf n F ≫ hcDirect hg n ((directImage f).obj F)
          naturality F G a := by
            change (Hc Y n).map a ≫ hcDirect hf n G ≫ hcDirect hg n ((directImage f).obj G) =
              (hcDirect hf n F ≫ hcDirect hg n ((directImage f).obj F)) ≫
                (Hc Y'' n).map ((directImage g).map ((directImage f).map a))
            rw [← Category.assoc, hcDirect_naturality, Category.assoc, hcDirect_naturality,
              Category.assoc] })
      (fun n S => by
        change hcδ n S ≫ hcDirect hf (n + 1) S.obj.X₁ ≫
          hcDirect hg (n + 1) ((directImage f).obj S.obj.X₁) =
            (hcDirect hf n S.obj.X₃ ≫ hcDirect hg n ((directImage f).obj S.obj.X₃)) ≫
              hcδ n (directImageSequence hg (directImageSequence hf S))
        have h := hcDirect_δ hg n (directImageSequence hf S)
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ hcDirect hg (n + 1) ((directImage f).obj S.obj.X₁))
          (hcDirect_δ hf n S)).trans ?_
        refine (Category.assoc _ _ _).trans ?_
        exact (congrArg (hcDirect hf n S.obj.X₃ ≫ ·) h).trans (Category.assoc _ _ _).symm)
  have h : (closedDeltaIso hfg).hom = ψ := by
    apply compactDelta_hom_ext
    apply NatTrans.ext
    funext G
    change hcDirect hfg 0 G = hcDirect hf 0 G ≫ hcDirect hg 0 ((directImage f).obj G)
    have e : sectionsDirect hfg G =
        sectionsDirect hf G ≫ sectionsDirect hg ((directImage f).obj G) := by
      apply ModuleCat.hom_ext
      ext s
      rfl
    rw [hcDirect_zero, hcDirect_zero, hcDirect_zero, e]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rfl
  exact congrArg (fun k => (CohomologicalDeltaFunctor.Hom.app k n).app F) h

end MathlibExt.AlgebraicGeometry.GeometricVerdierDuality
