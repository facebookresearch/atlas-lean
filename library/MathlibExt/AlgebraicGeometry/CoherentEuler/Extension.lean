/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Coherent
public import MathlibExt.AlgebraicGeometry.IdealSheaf.ReducedImage
public import MathlibExt.AlgebraicGeometry.LineSectionScalars
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Data.DFinsupp.WellFounded

/-!
# Supports, extension from affine open subsets and closures of points

`SuppIn F T` says that the sheaf of modules `F` has no sections over the open subsets disjoint from
`T`. The sheaf `loc V F` is the direct image of the restriction of `F` to the open subset `V`, with
its unit `locUnit V F : F ⟶ loc V F`. If the inclusion `Spec κ(x) ⟶ X` of a point `x` is
quasi-compact, `ptClosure x` is the reduced closed subscheme on the closure of `x`.

* `IsQC.loc`: if intersections of affine open subsets are affine and `V` is affine, `loc V F` is
  quasi-coherent when `F` is.
* `suppIn_kernel_locUnit`, `suppIn_cokernel_locUnit`: if `F` is supported in the closed subset `T`,
  the kernel and the cokernel of `locUnit V F` are supported in `T \ V`.
* `locUnit_bijective`: in this case, `locUnit V F` is bijective over the open subsets disjoint from
  `T \ V`.
* `isIntegral_ptClosure`: the scheme `ptClosure x` is integral.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries SectionExt
open LineSectionScalars (fromTop compatibleSections)

universe u

variable {X : Scheme.{u}}

-- Intersections of affine open subsets are affine.
def AffInf (X : Scheme.{u}) : Prop :=
  ∀ U V : X.Opens, IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V)

/-! ### Supports -/

-- `F` is supported in `T`: it has no sections over open subsets disjoint from `T`.
def SuppIn (F : X.Modules) (T : Set X) : Prop :=
  ∀ U : X.Opens, Disjoint (U : Set X) T → Subsingleton Γ(F, U)

theorem SuppIn.mono {F : X.Modules} {T T' : Set X} (hF : SuppIn F T) (h : T ⊆ T') : SuppIn F T' :=
  fun U hU ↦ hF U (hU.mono_right h)

theorem suppIn_univ (F : X.Modules) : SuppIn F Set.univ := fun W hW ↦ by
  have hW' : W = ⊥ := by
    ext x
    simp only [Set.disjoint_univ] at hW
    simp [hW]
  rw [hW']
  exact subsingleton_sections_bot F

theorem SuppIn.of_mono {F G : X.Modules} (φ : F ⟶ G) [Mono φ] {T : Set X} (hG : SuppIn G T) :
    SuppIn F T := fun U hU ↦ by
  have := hG U hU
  exact (injective_app_of_mono φ U).subsingleton

theorem subsingleton_of_basis {F : X.Modules} {U : X.Opens}
    (h : ∀ x ∈ U, ∃ V : X.Opens, x ∈ V ∧ V ≤ U ∧ Subsingleton Γ(F, V)) : Subsingleton Γ(F, U) := by
  choose! V hxV hVU hV using h
  refine ⟨fun s t ↦ eq_of_cover F (fun x : U ↦ V x.1) (fun x ↦ hVU _ x.2)
    (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV x hx⟩) fun x ↦ ?_⟩
  have := hV _ x.2
  exact Subsingleton.elim _ _

theorem SuppIn.of_epi {F G : X.Modules} (φ : F ⟶ G) [hφ : Epi φ] {T : Set X}
    (hF : SuppIn F T) : SuppIn G T := fun U hU ↦ by
  refine subsingleton_of_forall_eq 0 fun s ↦ ?_
  have h := (Scheme.Modules.Hom.epi_iff_locallySurjective φ).1 hφ U s
  choose! V i hxV t ht using h
  refine eq_of_cover G (fun x : U ↦ V x.1) (fun x ↦ i _ x.2)
    (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV x hx⟩) fun x ↦ ?_
  have := hF (V x.1) (hU.mono_left (i _ x.2))
  rw [rs_zero]
  exact (ht x.1 x.2).symm.trans (by rw [Subsingleton.elim (t x.1) 0, map_zero])

theorem eq_of_local {F : X.Modules} {U : X.Opens} {s t : Γ(F, U)}
    (h : ∀ x ∈ U, ∃ (V : X.Opens) (i : V ≤ U), x ∈ V ∧ rs F i s = rs F i t) : s = t := by
  choose! V i hxV hV using h
  exact eq_of_cover F (fun x : U ↦ V x.1) (fun x ↦ i _ x.2)
    (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV x hx⟩) fun x ↦ hV _ x.2

-- A morphism of sheaves of modules which is bijective on sections is an isomorphism.
theorem isIso_of_app_bijective {F G : X.Modules} (φ : F ⟶ G)
    (h : ∀ U : X.Opens, Function.Bijective (φ.app U)) : IsIso φ :=
  Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun U ↦ (ConcreteCategory.isIso_iff_bijective _).2 (h U)

theorem app_bijective_of_isIso {F G : X.Modules} (φ : F ⟶ G) [IsIso φ] (U : X.Opens) :
    Function.Bijective (φ.app U) := (ConcreteCategory.isIso_iff_bijective _).1 inferInstance

/-! ### Extension from an affine open subset -/

section Loc

variable (V : X.Opens) (F : X.Modules)

-- The direct image of the restriction of `F` to `V`.
abbrev loc : X.Modules := (cut V.ι).obj F

-- The restriction map.
abbrev locUnit : F ⟶ loc V F := (cutUnit V.ι).app F

theorem im_pre (U : X.Opens) : V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = V ⊓ U := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]

-- Sections of the extension over `U` are sections of `F` over `V ⊓ U`.
def locSec (U : X.Opens) (s : Γ(loc V F, U)) : Γ(F, V ⊓ U) :=
  rs F (im_pre V U).ge (show Γ(F, V.ι ''ᵁ (V.ι ⁻¹ᵁ U)) from s)

-- Sections of `F` over `V ⊓ U` as sections of the extension over `U`.
def locMk (U : X.Opens) (s : Γ(F, V ⊓ U)) : Γ(loc V F, U) :=
  show Γ(F, V.ι ''ᵁ (V.ι ⁻¹ᵁ U)) from rs F (im_pre V U).le s

theorem locSec_locMk (U : X.Opens) (s : Γ(F, V ⊓ U)) : locSec V F U (locMk V F U s) = s := by
  exact (rs_rs F _ _ s).trans (rs_self F _ s)

private theorem locMk_locSec (U : X.Opens) (s : Γ(loc V F, U)) :
    locMk V F U (locSec V F U s) = s := by
  exact (rs_rs F _ _ _).trans (rs_self F _ _)

theorem locSec_injective (U : X.Opens) : Function.Injective (locSec V F U) :=
  Function.LeftInverse.injective (locMk_locSec V F U)

theorem locSec_unit (U : X.Opens) (s : Γ(F, U)) :
    locSec V F U ((locUnit V F).app U s) = rs F inf_le_right s :=
  rs_rs F (V.ι.image_preimage_le U) (im_pre V U).ge s

theorem locSec_rs {U W : X.Opens} (h : W ≤ U) (s : Γ(loc V F, U)) :
    locSec V F W (rs (loc V F) h s) = rs F (inf_le_inf_left V h) (locSec V F U s) := by
  refine (rs_rs F (V := V.ι ''ᵁ (V.ι ⁻¹ᵁ W)) (V.ι.image_mono (V.ι.preimage_mono h)) _
    (show Γ(F, V.ι ''ᵁ (V.ι ⁻¹ᵁ U)) from s)).trans (rs_rs F _ _ _).symm

theorem locSec_zero (U : X.Opens) : locSec V F U 0 = 0 := map_zero _

theorem locSec_smul (U : X.Opens) (a : Γ(X, U)) (s : Γ(loc V F, U)) :
    locSec V F U (a • s) = ro (inf_le_right : V ⊓ U ≤ U) a • locSec V F U s := by
  have h : (V.ι.appIso (V.ι ⁻¹ᵁ U)).inv (V.ι.app U a) = ro (V.ι.image_preimage_le U) a :=
    ConcreteCategory.congr_hom (V.ι.app_appIso_inv U) a
  have h' : (show Γ(F, V.ι ''ᵁ (V.ι ⁻¹ᵁ U)) from a • s) =
      (V.ι.appIso (V.ι ⁻¹ᵁ U)).inv (V.ι.app U a) •
        (show Γ(F, V.ι ''ᵁ (V.ι ⁻¹ᵁ U)) from s) := rfl
  refine (congrArg (rs F (im_pre V U).ge) h').trans ?_
  rw [h, rs_smul, ro_ro]
  rfl

variable {V F}

-- The extension of a quasi-coherent sheaf from an affine open subset is quasi-coherent.
theorem IsQC.loc (hX : AffInf X) (hV : IsAffineOpen V) (hF : IsQC F) : IsQC (loc V F) := by
  refine .mk' (fun U hU f s hs ↦ ?_) (fun U hU f t ↦ ?_)
  all_goals
    have hW : IsAffineOpen (V ⊓ U) := hX V U hV hU
    have e : X.basicOpen (ro (inf_le_right : V ⊓ U ≤ U) f) = V ⊓ X.basicOpen f := by
      refine (X.basicOpen_res _ _).trans ?_
      rw [inf_assoc, inf_eq_right.2 (X.basicOpen_le f)]
  · have h := congrArg (locSec V F _) hs
    rw [locSec_rs, locSec_zero] at h
    obtain ⟨n, hn⟩ := hF.tors' hW (ro inf_le_right f) (locSec V F U s)
      (rs_eq_zero_of_eq F _ _ e _ h)
    refine ⟨n, locSec_injective V F U ?_⟩
    rw [locSec_smul, locSec_zero, ro_pow, hn]
  · obtain ⟨n, s, hs⟩ := hF.ext' hW (ro inf_le_right f) (rs F e.le (locSec V F _ t))
    refine ⟨n, locMk V F U s, locSec_injective V F _ ?_⟩
    have h := congrArg (rs F e.ge) hs
    rw [rs_rs, rs_smul, rs_rs, rs_self, ro_pow, ro_ro, ro_ro] at h
    rw [locSec_rs, locSec_locMk, ← ro_pow, locSec_smul, ro_pow, ro_pow, ro_ro]
    exact h

theorem suppIn_kernel_locUnit {T : Set X} (hT : IsClosed T) (hF : SuppIn F T) :
    SuppIn (kernel (locUnit V F)) (T \ V) := by
  intro U hU
  refine subsingleton_of_forall_eq 0 fun s ↦ injective_app_of_mono (kernel.ι (locUnit V F)) U ?_
  rw [map_zero]
  have h₀ : (locUnit V F).app U ((kernel.ι (locUnit V F)).app U s) = 0 := by
    have := congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U s) (kernel.condition (locUnit V F))
    exact this
  have h := congrArg (locSec V F U) h₀
  rw [locSec_unit, locSec_zero] at h
  refine eq_of_local fun x hx ↦ ?_
  by_cases hxV : x ∈ V
  · exact ⟨V ⊓ U, inf_le_right, ⟨hxV, hx⟩, by rw [h, rs_zero]⟩
  · have hxT : x ∉ T := fun hxT ↦ Set.disjoint_left.1 hU hx ⟨hxT, hxV⟩
    let W : X.Opens := U ⊓ ⟨Tᶜ, hT.isOpen_compl⟩
    have : Subsingleton Γ(F, W) := hF W (Set.disjoint_left.2 fun y hy ↦ hy.2)
    exact ⟨W, inf_le_left, ⟨hx, hxT⟩, Subsingleton.elim _ _⟩

private theorem exists_locUnit_eq {T : Set X} (hT : IsClosed T) (hF : SuppIn F T) {W : X.Opens}
    (hW : Disjoint (W : Set X) (T \ V)) (q : Γ(loc V F, W)) :
    ∃ r : Γ(F, W), (locUnit V F).app W r = q := by
  let W' : X.Opens := W ⊓ ⟨Tᶜ, hT.isOpen_compl⟩
  have hsub : Subsingleton Γ(F, (V ⊓ W) ⊓ W') := hF _ (Set.disjoint_left.2 fun y hy ↦ hy.2.2)
  obtain ⟨r, hr, -⟩ := FlatBaseChange.glue₂ (U₁ := V ⊓ W) (U₂ := W') rfl rfl F (locSec V F W q) 0
    (Subsingleton.elim _ _)
  have e : W ≤ (V ⊓ W) ⊔ W' := by
    intro x hx
    by_cases hxV : x ∈ V
    · exact Or.inl ⟨hxV, hx⟩
    · exact Or.inr ⟨hx, fun hxT ↦ Set.disjoint_left.1 hW hx ⟨hxT, hxV⟩⟩
  refine ⟨rs F e r, locSec_injective V F W ?_⟩
  rw [locSec_unit, rs_rs]
  exact hr

theorem suppIn_cokernel_locUnit {T : Set X} (hT : IsClosed T) (hF : SuppIn F T) :
    SuppIn (cokernel (locUnit V F)) (T \ V) := by
  intro U hU
  refine subsingleton_of_forall_eq 0 fun c ↦ eq_of_local fun x hx ↦ ?_
  obtain ⟨W, i, hxW, q, hq⟩ := (Scheme.Modules.Hom.epi_iff_locallySurjective
    (cokernel.π (locUnit V F))).1 inferInstance U c x hx
  refine ⟨W, i, hxW, ?_⟩
  obtain ⟨r, rfl⟩ := exists_locUnit_eq hT hF (hU.mono_left i) q
  rw [rs_zero]
  refine hq.symm.trans ?_
  exact congrArg (fun φ ↦ Scheme.Modules.Hom.app φ W r) (cokernel.condition (locUnit V F))

-- Restriction from `W` to `V ⊓ W` is bijective for sheaves supported in `T` when `W` does not
-- meet `T \ V`.
theorem rs_bijective {T : Set X} (hT : IsClosed T) (hF : SuppIn F T) {W : X.Opens}
    (hW : Disjoint (W : Set X) (T \ V)) :
    Function.Bijective (rs F (inf_le_right : V ⊓ W ≤ W)) := by
  constructor
  · intro t t' h
    refine eq_of_local fun x hx ↦ ?_
    by_cases hxV : x ∈ V
    · exact ⟨V ⊓ W, inf_le_right, ⟨hxV, hx⟩, h⟩
    · have hxT : x ∉ T := fun hxT ↦ Set.disjoint_left.1 hW hx ⟨hxT, hxV⟩
      let W' : X.Opens := W ⊓ ⟨Tᶜ, hT.isOpen_compl⟩
      have : Subsingleton Γ(F, W') := hF W' (Set.disjoint_left.2 fun y hy ↦ hy.2)
      exact ⟨W', inf_le_left, ⟨hx, hxT⟩, Subsingleton.elim _ _⟩
  · intro t
    obtain ⟨r, hr⟩ := exists_locUnit_eq hT hF hW (locMk V F W t)
    refine ⟨r, ?_⟩
    rw [← locSec_unit, hr, locSec_locMk]

theorem locUnit_bijective {T : Set X} (hT : IsClosed T) (hF : SuppIn F T) {W : X.Opens}
    (hW : Disjoint (W : Set X) (T \ V)) : Function.Bijective ((locUnit V F).app W) := by
  have h₁ := rs_bijective hT hF hW
  have h₃ : Function.Bijective (locSec V F W ∘ (locUnit V F).app W) := by
    have : locSec V F W ∘ (locUnit V F).app W = rs F (inf_le_right : V ⊓ W ≤ W) :=
      funext fun t ↦ locSec_unit V F W t
    rwa [this]
  have h₄ : Function.Bijective (locSec V F W) :=
    ⟨locSec_injective V _ W, fun t ↦ ⟨locMk V _ W t, locSec_locMk V _ W t⟩⟩
  exact (Function.Bijective.of_comp_iff' h₄ _).1 h₃

end Loc

/-! ### Morphisms out of the structure sheaf -/

theorem fromTop_app_apply (M : X.Modules) (s : Γ(M, ⊤)) (U : X.Opens) (a : Γ(X, U)) :
    (fromTop M s).app U a = a • rs M le_top s := by
  have h : (fromTop M s).app U (1 : Γ(X, U)) = rs M le_top s :=
    congrArg (fun t ↦ t.val (op U)) (M.unitHomEquiv.apply_symm_apply (compatibleSections M s))
  have h' := (fromTop M s).app_smul (U := U) a (1 : Γ(X, U))
  rw [h] at h'
  refine Eq.trans ?_ h'
  congr 1
  exact (mul_one a).symm

theorem hom_eq_zero_of_affine {F G : X.Modules} (φ : F ⟶ G)
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ s, φ.app U s = 0) : φ = 0 := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext s
  refine eq_of_local fun x hx ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (a := x) hx U.isOpen
  have hVU' : V ≤ U := hVU
  refine ⟨V, hVU', hxV, ?_⟩
  exact (app_rs φ hVU' s).symm.trans ((h V hV _).trans (rs_zero G hVU').symm)

-- Two quotients with the same kernel over affine open subsets are isomorphic.
def isoOfKer {P A B : X.Modules} (p : P ⟶ A) (q : P ⟶ B) [Epi p] [Epi q]
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ s : Γ(P, U), p.app U s = 0 ↔ q.app U s = 0) :
    A ≅ B :=
  have h₁ : kernel.ι p ≫ q = 0 := hom_eq_zero_of_affine _ fun U hU s ↦
    (h U hU _).1 (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U s) (kernel.condition p))
  have h₂ : kernel.ι q ≫ p = 0 := hom_eq_zero_of_affine _ fun U hU s ↦
    (h U hU _).2 (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U s) (kernel.condition q))
  { hom := Abelian.epiDesc p q h₁
    inv := Abelian.epiDesc q p h₂
    hom_inv_id := by
      rw [← cancel_epi p, ← Category.assoc, Abelian.comp_epiDesc, Abelian.comp_epiDesc,
        Category.comp_id]
    inv_hom_id := by
      rw [← cancel_epi q, ← Category.assoc, Abelian.comp_epiDesc, Abelian.comp_epiDesc,
        Category.comp_id] }

/-! ### The closed subscheme with a given generic point -/

section PointClosure

variable (x : X) [QuasiCompact (X.fromSpecResidueField x)]

-- The reduced closed subscheme on the closure of a point.
abbrev ptClosure : Scheme.{u} := (X.fromSpecResidueField x).image

-- Its inclusion.
abbrev ptClosureι : ptClosure x ⟶ X := (X.fromSpecResidueField x).imageι

theorem range_ptClosureι : Set.range (ptClosureι x) = closure {x} := by
  rw [Scheme.Hom.range_imageι, Scheme.range_fromSpecResidueField]

instance isIntegral_ptClosure : IsIntegral (ptClosure x) := by
  have : IsReduced (Spec (X.residueField x)) := inferInstance
  have : IsReduced (ptClosure x) := inferInstance
  have : IrreducibleSpace (ptClosure x) := by
    obtain ⟨z, hz⟩ : x ∈ Set.range (ptClosureι x) := by
      rw [range_ptClosureι]; exact subset_closure rfl
    have h : closure {z} = (⊤ : Set (ptClosure x)) := by
      rw [(ptClosureι x).isClosedEmbedding.isInducing.closure_eq_preimage_closure_image,
        Set.image_singleton, hz, ← range_ptClosureι, Set.preimage_range]
      rfl
    rw [irreducibleSpace_def, ← h]
    exact isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem ptClosureι_app_eq_zero_iff {U : X.Opens} (hU : IsAffineOpen U) (a : Γ(X, U)) :
    (ptClosureι x).app U a = 0 ↔ x ∉ X.basicOpen a := by
  let f := X.fromSpecResidueField x
  have h₁ : (ptClosureι x).app U a = 0 ↔ f.app U a = 0 := by
    have h := (f.ker.ker_subschemeι_app ⟨U, hU⟩).trans (f.ker_apply ⟨U, hU⟩)
    exact ⟨fun ha ↦ h.le (show a ∈ RingHom.ker _ from ha),
      fun ha ↦ h.ge (show a ∈ RingHom.ker _ from ha)⟩
  have : IsReduced (Spec (X.residueField x)) := inferInstance
  rw [h₁, ← basicOpen_eq_bot_iff, ← f.preimage_basicOpen]
  constructor
  · intro h hx
    have z : Spec (X.residueField x) := default
    have hz : z ∈ f ⁻¹ᵁ X.basicOpen a := by
      change f z ∈ X.basicOpen a
      rwa [X.fromSpecResidueField_apply]
    rw [h] at hz
    exact hz
  · intro h
    refine eq_bot_iff.2 fun z hz ↦ h ?_
    have : f z ∈ X.basicOpen a := hz
    rwa [X.fromSpecResidueField_apply] at this

end PointClosure

-- The map from the structure sheaf to the direct image of the structure sheaf of another scheme.
abbrev toPush {Z : Scheme.{u}} (i : Z ⟶ X) :
    structureModule X ⟶ (Scheme.Modules.pushforward i).obj (structureModule Z) :=
  SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom

theorem toPush_app {Z : Scheme.{u}} (i : Z ⟶ X) (U : X.Opens) (a : Γ(X, U)) :
    (toPush i).app U a = i.app U a := rfl

instance epi_toPush {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] : Epi (toPush i) := by
  refine (Scheme.Modules.Hom.epi_iff_locallySurjective _).2 fun U s x hx ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (a := x) hx U.isOpen
  have hVU' : V ≤ U := hVU
  obtain ⟨a, ha⟩ := i.app_surjective V hV
    (rs ((Scheme.Modules.pushforward i).obj (structureModule Z)) hVU' s)
  exact ⟨V, hVU', hxV, a, (toPush_app i V a).trans ha⟩

theorem app_kernel_ι {F G : X.Modules} (φ : F ⟶ G) (U : X.Opens) (s : Γ(kernel φ, U)) :
    φ.app U ((kernel.ι φ).app U s) = 0 :=
  congrArg (fun ψ ↦ Scheme.Modules.Hom.app ψ U s) (kernel.condition φ)

theorem app_cokernel_π {F G : X.Modules} (φ : F ⟶ G) (U : X.Opens) (s : Γ(F, U)) :
    (cokernel.π φ).app U (φ.app U s) = 0 :=
  congrArg (fun ψ ↦ Scheme.Modules.Hom.app ψ U s) (cokernel.condition φ)

theorem app_image_fac {F G : X.Modules} (φ : F ⟶ G) (U : X.Opens) (s : Γ(F, U)) :
    (Abelian.image.ι φ).app U ((Abelian.factorThruImage φ).app U s) = φ.app U s :=
  congrArg (fun ψ ↦ Scheme.Modules.Hom.app ψ U s) (Abelian.image.fac φ)

theorem exists_kernel_ι_eq {F G : X.Modules} (φ : F ⟶ G) (U : X.Opens) (s : Γ(F, U))
    (hs : φ.app U s = 0) : ∃ t, (kernel.ι φ).app U t = s :=
  exists_app_eq_of_exact (S := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ))
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel φ)) U s hs

-- If a section dies in the cokernel, it comes locally from the source.
theorem exists_local_preimage {F G : X.Modules} (φ : F ⟶ G) {U : X.Opens} (t : Γ(G, U))
    (ht : (cokernel.π φ).app U t = 0) (x : X) (hx : x ∈ U) :
    ∃ (W : X.Opens) (i : W ≤ U), x ∈ W ∧ ∃ q : Γ(F, W), φ.app W q = rs G i t := by
  obtain ⟨r, rfl⟩ := Scheme.Modules.exists_app_eq_of_shortExact
    (ShortComplex.kernelSequence_shortExact (cokernel.π φ)) U t ht
  obtain ⟨W, i, hxW, q, hq⟩ := (Scheme.Modules.Hom.epi_iff_locallySurjective
    (Abelian.factorThruImage φ)).1 inferInstance U r x hx
  refine ⟨W, i, hxW, q, ?_⟩
  rw [← app_image_fac, hq]
  exact app_rs _ i r

theorem isZero_of_affine {F : X.Modules}
    (h : ∀ U : X.Opens, IsAffineOpen U → Subsingleton Γ(F, U)) : IsZero F :=
  (IsZero.iff_id_eq_zero F).2 (hom_eq_zero_of_affine _ fun U hU s ↦ by
    have := h U hU
    exact Subsingleton.elim _ _)

theorem subsingleton_of_isZero {F : X.Modules} (hF : IsZero F) (U : X.Opens) :
    Subsingleton Γ(F, U) := by
  refine subsingleton_of_forall_eq 0 fun s ↦ ?_
  have h := congrArg (fun ψ ↦ Scheme.Modules.Hom.app ψ U s) ((IsZero.iff_id_eq_zero F).1 hF)
  exact h

end MathlibExt.AlgebraicGeometry.ModulesCohomology
