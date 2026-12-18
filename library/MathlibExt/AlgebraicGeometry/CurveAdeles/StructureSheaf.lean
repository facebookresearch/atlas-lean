/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

import MathlibExt.AlgebraicGeometry.CurveAdeles.Cohomology
import MathlibExt.AlgebraicGeometry.Modules.CechOne
import MathlibExt.AlgebraicGeometry.Modules.FlasqueAcyclic
import MathlibExt.AlgebraicGeometry.SphericalTwists.AffineVanishing
import MathlibExt.AlgebraicGeometry.VanishingIdeal
import MathlibExt.CategoryTheory.Abelian.RightDerived.DegreeOne
import MathlibExt.CategoryTheory.Abelian.RightDerivedLinear
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.Tactic

/-!
# The first cohomology of the structure sheaf of a curve is finite-dimensional

Let `X` be a reduced Noetherian scheme, separated and of finite type over a field `k`, of Krull
dimension at most one. This file proves that `H¹(X, 𝒪_X)` is finite-dimensional over `k`. The scheme
`X` may be reducible and singular, and need not be proper.

## Main results

* `CurveAdeles.finiteDimensional_cohomology_one_structureModule_of_isIntegral`: the case of an
  integral scheme.
* `CurveAdeles.finiteDimensional_cohomology_one_pushforward`: finite-dimensionality of the first
  cohomology passes to direct images along closed immersions.
* `CurveAdeles.finiteDimensional_cohomology_one_structureModule`: the general case.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus (sectionsPushforwardIso)
open MathlibExt.AlgebraicGeometry.RationalFunctionModules

universe u

namespace CurveAdeles

section Integral

variable {C : Scheme.{u}} [IsIntegral C]

/-- The canonical morphism from the structure sheaf of an integral scheme to the sheaf of rational
functions. -/
private noncomputable def toRationalFunctions (C : Scheme.{u}) [IsIntegral C] :
    structureModule C ⟶ rationalFunctions C :=
  SheafOfModules.unitToPushforwardObjUnit (fromSpecFunctionField C).toRingCatSheafHom

private theorem app_comp_functionFieldSectionsIso (U : C.Opens) [Nonempty U] :
    (fromSpecFunctionField C).app U ≫ (functionFieldSectionsIso U).hom =
      C.germToFunctionField U := by
  have happ : (fromSpecFunctionField C).app U =
      C.germToFunctionField U ≫ (Scheme.ΓSpecIso C.functionField).inv ≫
        (Spec C.functionField).presheaf.map (homOfLE le_top).op :=
    Scheme.fromSpecStalk_app (genericPoint_mem U)
  rw [happ, functionFieldSectionsIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
  rw [← Functor.map_comp_assoc,
    Subsingleton.elim ((homOfLE le_top).op ≫
      (eqToIso (fromSpecFunctionField_preimage U)).op.inv) (𝟙 _)]
  simp

private theorem toRationalFunctions_app (U : C.Opens) [Nonempty U] (t : Γ(C, U)) :
    (toRationalFunctions C).app U t =
      (rationalFunctionsEquiv U).symm (C.germToFunctionField U t) := by
  rw [LinearEquiv.eq_symm_apply]
  exact congr($(app_comp_functionFieldSectionsIso U) t)

private theorem mono_toRationalFunctions : Mono (toRationalFunctions C) := by
  refine ⟨fun a b hab ↦ ?_⟩
  ext U m
  by_cases hU : Nonempty U
  · have h := congr($(congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U) hab) m)
    have h1 := (toRationalFunctions_app U (a.app U m)).symm.trans
      (h.trans (toRationalFunctions_app U (b.app U m)))
    exact C.germToFunctionField_injective U ((rationalFunctionsEquiv U).symm.injective h1)
  · exact TopCat.Presheaf.section_ext (⟨(structureModule C).presheaf, (structureModule C).isSheaf⟩ :
      TopCat.Sheaf Ab.{u} C) _ _ _ fun x hx ↦ absurd ⟨⟨x, hx⟩⟩ hU

variable {k : Type u} [Field k] {f : C ⟶ Spec (.of k)}

/-- Let `C` be an integral scheme, separated and of finite type over a field `k` and of Krull
dimension at most one. Then `H¹(C, 𝒪_C)` is finite-dimensional over `k`. -/
theorem finiteDimensional_cohomology_one_structureModule_of_isIntegral [IsSeparated f]
    [LocallyOfFiniteType f] [IsNoetherian C] (hdim : topologicalKrullDim C ≤ 1) :
    FiniteDimensional k (cohomology f (structureModule C) 1) := by
  let _ : Algebra k C.functionField :=
    ((C.germToFunctionField ⊤).hom.comp (globalScalarMap f)).toAlgebra
  have hf : ∀ c : k, algebraMap k C.functionField c =
      C.germToFunctionField ⊤ (globalScalarMap f c) := fun _ ↦ rfl
  have := mono_toRationalFunctions (C := C)
  obtain ⟨e⟩ := nonempty_cohomology_one_equiv hf hdim (a := 1) (toRationalFunctions C) (by
    intro x g
    have h1 : (∃ o ∈ localRings hf x, g = ((1 : (adeles (localRings hf))ˣ) :
        adeles (localRings hf)).1 x * o) ↔ g ∈ localRings hf x := by
      constructor
      · rintro ⟨o, ho, rfl⟩
        exact (one_mul o).symm ▸ ho
      · exact fun h ↦ ⟨g, h, (one_mul g).symm⟩
    rw [h1]
    constructor
    · rintro ⟨U, hx, t, ht⟩
      have : Nonempty U := ⟨⟨x, hx⟩⟩
      refine ⟨C.presheaf.germ U x hx t, ?_⟩
      have h2 := (rationalFunctionsEquiv U).symm.injective
        ((toRationalFunctions_app U t).symm.trans ht)
      rw [← h2]
      exact C.algebraMap_germ_eq_germToFunctionField hx t
    · rintro ⟨s, rfl⟩
      obtain ⟨U, hx, t, rfl⟩ := C.presheaf.exists_germ_eq s
      have : Nonempty U := ⟨⟨x, hx⟩⟩
      refine ⟨U, hx, t, (toRationalFunctions_app U t).trans ?_⟩
      congr 1
      exact (C.algebraMap_germ_eq_germToFunctionField hx t).symm)
  have := finiteDimensional_coker_localRings hf hdim
  exact Module.Finite.equiv e.symm

end Integral

section ClosedImmersion

open MathlibExt.AlgebraicGeometry.SectionExt (injSC injSC_shortExact)
open MathlibExt.AlgebraicGeometry.FlasqueModules (flq_of_injective)

variable {X Y : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i]

/-- The direct image of sheaves of modules along a closed immersion preserves epimorphisms. -/
private theorem epi_pushforward_map {M N : Y.Modules} (φ : M ⟶ N) [Epi φ] :
    Epi ((Scheme.Modules.pushforward i).map φ) := by
  rw [Scheme.Modules.Hom.epi_iff_locallySurjective]
  intro U s x hx
  by_cases hxi : x ∈ Set.range i
  · obtain ⟨y, rfl⟩ := hxi
    obtain ⟨W, hW, hyW, t, ht⟩ := (Scheme.Modules.Hom.epi_iff_locallySurjective φ).mp ‹_›
      (i ⁻¹ᵁ U) s y hx
    obtain ⟨V, hV, hVW⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp W.isOpen
    let V' : X.Opens := ⟨V, hV⟩ ⊓ U
    have hV' : i ⁻¹ᵁ V' ≤ W := fun z hz ↦ by
      change z ∈ (W : Set Y)
      rw [← hVW]
      exact hz.1
    have hyV : i y ∈ V := by
      have : y ∈ i ⁻¹' V := hVW ▸ hyW
      exact this
    refine ⟨V', inf_le_right, ⟨hyV, hx⟩, M.restr hV' t, ?_⟩
    refine (Scheme.Modules.app_restr φ hV' t).trans ?_
    rw [ht]
    exact N.restr_restr hV' hW s
  · let V : X.Opens := U ⊓ ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    refine ⟨V, inf_le_left, ⟨hx, hxi⟩, 0, ?_⟩
    exact TopCat.Presheaf.section_ext (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab.{u} Y) (i ⁻¹ᵁ V)
      _ _ fun z hz ↦ absurd ⟨z, rfl⟩ hz.2

variable {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

/-- Let `i : Y ⟶ X` be a closed immersion of schemes over a field `k` and `G` a sheaf of modules on
`Y`. If `H¹(Y, G)` is finite-dimensional, so is `H¹(X, i_* G)`. -/
theorem finiteDimensional_cohomology_one_pushforward (G : Y.Modules)
    (h : FiniteDimensional k (cohomology (i ≫ f) G 1)) :
    FiniteDimensional k (cohomology f ((Scheme.Modules.pushforward i).obj G) 1) := by
  let P := Scheme.Modules.pushforward i
  let S := injSC G
  have hS : S.ShortExact := injSC_shortExact G
  have := hS.mono_f
  have := hS.epi_g
  have hP : (S.map P).ShortExact :=
    { exact := hS.exact.map_of_mono_of_preservesKernel P hS.mono_f inferInstance
      mono_f := inferInstanceAs (Mono (P.map S.f))
      epi_g := epi_pushforward_map i S.g }
  have hflq := flq_of_injective S.X₂
  have h1 : IsZero (((sectionsFunctor f).rightDerived 1).obj (S.map P).X₂) :=
    Scheme.Modules.isZero_rightDerived_one_of_flasque f _ fun U V h ↦ hflq (i.preimage_mono h)
  have h2 : IsZero (((sectionsFunctor (i ≫ f)).rightDerived 1).obj S.X₂) :=
    Scheme.Modules.isZero_rightDerived_one_of_flasque (i ≫ f) _ hflq
  obtain ⟨e₁⟩ := (sectionsFunctor f).nonempty_rightDerived_one_equiv_of_isZero _ hP h1
  obtain ⟨e₂⟩ := (sectionsFunctor (i ≫ f)).nonempty_rightDerived_one_equiv_of_isZero _ hS h2
  have h3 : FiniteDimensional k ((sectionsFunctor (i ≫ f)).obj S.X₃ ⧸
      LinearMap.range ((sectionsFunctor (i ≫ f)).map S.g).hom) := by
    have : FiniteDimensional k (((sectionsFunctor (i ≫ f)).rightDerived 1).obj S.X₁) := h
    exact Module.Finite.equiv e₂
  let σ := sectionsPushforwardIso i f
  let q : ((sectionsFunctor (i ≫ f)).obj S.X₃ ⧸
      LinearMap.range ((sectionsFunctor (i ≫ f)).map S.g).hom) →ₗ[k]
      ((sectionsFunctor f).obj (P.obj S.X₃) ⧸
        LinearMap.range ((sectionsFunctor f).map (P.map S.g)).hom) :=
    Submodule.mapQ _ _ (σ.hom.app S.X₃).hom (by
      rintro _ ⟨x, rfl⟩
      exact ⟨σ.hom.app S.X₂ x, (congr($(σ.hom.naturality S.g) x)).symm⟩)
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (σ.hom.app S.X₃)).2 y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have : FiniteDimensional k ((sectionsFunctor f).obj (S.map P).X₃ ⧸
      LinearMap.range ((sectionsFunctor f).map (S.map P).g).hom) := Module.Finite.of_surjective q hq
  exact Module.Finite.equiv e₁.symm

end ClosedImmersion

section Reduced

attribute [local instance] Abelian.hasFiniteBiproducts

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

/-- The homomorphism from `k` to the functions on an open subset of a scheme over `k`. -/
private noncomputable def scalarMap (U : X.Opens) : k →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom.comp (globalScalarMap f)

/-- The sections of a sheaf of modules over an open subset, as a vector space over `k`. -/
private def LocalSections (_f : X ⟶ Spec (.of k)) (F : X.Modules) (U : X.Opens) : Type u := Γ(F, U)

private noncomputable instance instAddCommGroupLocalSections (F : X.Modules) (U : X.Opens) :
    AddCommGroup (LocalSections f F U) := inferInstanceAs (AddCommGroup Γ(F, U))

private noncomputable instance instModuleLocalSections (F : X.Modules) (U : X.Opens) :
    Module k (LocalSections f F U) := Module.compHom Γ(F, U) (scalarMap f U)

/-- A morphism of sheaves of modules on sections, as a linear map over `k`. -/
private noncomputable def appLinear {F G : X.Modules} (φ : F ⟶ G) (U : X.Opens) :
    LocalSections f F U →ₗ[k] LocalSections f G U where
  toFun := φ.app U
  map_add' := map_add _
  map_smul' c s := Scheme.Modules.Hom.app_smul φ (scalarMap f U c) s

/-- The restriction of global sections, as a linear map over `k`. -/
private noncomputable def restrLinear (F : X.Modules) (U : X.Opens) :
    (sectionsFunctor f).obj F →ₗ[k] LocalSections f F U where
  toFun := F.restr le_top
  map_add' := map_add _
  map_smul' c s := F.restr_smul (le_top : U ≤ ⊤) (globalScalarMap f c) s

/-- If `X` is quasi-compact and the sections of `F` over every affine open subset are
finite-dimensional over `k`, then so are the global sections of `F`. -/
private theorem finiteDimensional_sections_of_affine [CompactSpace X] (F : X.Modules)
    (h : ∀ U : X.Opens, IsAffineOpen U → FiniteDimensional k (LocalSections f F U)) :
    FiniteDimensional k ((sectionsFunctor f).obj F) := by
  obtain ⟨I, hI, hU⟩ := (isCompact_iff_finite_and_eq_biUnion_affineOpens (U := (⊤ : X.Opens))).mp
    isCompact_univ
  have := hI.to_subtype
  have := fun i : I ↦ h i.1 i.1.2
  refine FiniteDimensional.of_injective (LinearMap.pi fun i : I ↦ restrLinear f F i.1.1)
    fun s t hst ↦ ?_
  refine F.eq_of_restr_eq (fun i : I ↦ i.1.1) ?_ (fun i ↦ le_top) fun i ↦ congrFun hst i
  rw [iSup_subtype]
  exact hU.le

private theorem finite_quotient_span {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] [Ring.KrullDimLE 1 A] {c : A} (hc : c ≠ 0) :
    Module.Finite k (A ⧸ Ideal.span {c}) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hart : IsArtinian A (A ⧸ Ideal.span {c}) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp
      (isFiniteLength_quotient_span_singleton A (mem_nonZeroDivisors_of_ne_zero hc))).2
  have : IsArtinianRing (A ⧸ Ideal.span {c}) := isArtinian_of_tower A hart
  exact Module.finite_of_isArtinianRing k (A ⧸ Ideal.span {c})

section Components

variable (X) in
private theorem isQuasicoherent_structureModule :
    SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (structureModule X) := by
  have h : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf)
    (SheafOfModules.free PUnit.{u + 1}) := inferInstance
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso (coproductUniqueIso _) h

/-- The canonical morphism from the structure sheaf of `X` to the direct image of the structure
sheaf of a scheme over `X`. -/
private noncomputable def toDirectImage {Y : Scheme.{u}} (i : Y ⟶ X) :
    structureModule X ⟶ (Scheme.Modules.pushforward i).obj (structureModule Y) :=
  SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom

variable {J : Type u} {Y : J → Scheme.{u}} (i : ∀ j, Y j ⟶ X)

/-- The canonical morphism from the structure sheaf of `X` to the direct sum of the direct images
of the structure sheaves of the components. -/
private noncomputable def toComponents [Finite J] :
    structureModule X ⟶ ⨁ fun j ↦ (Scheme.Modules.pushforward (i j)).obj (structureModule (Y j)) :=
  biproduct.lift fun j ↦ toDirectImage (i j)

private theorem toComponents_π [Finite J] (j : J) :
    toComponents i ≫ biproduct.π (fun j ↦ (Scheme.Modules.pushforward (i j)).obj
      (structureModule (Y j))) j = toDirectImage (i j) :=
  biproduct.lift_π _ _

private theorem mono_toComponents [Finite J] (hinj : ∀ (U : X.Opens) (s : Γ(X, U)),
    (∀ j, (i j).app U s = 0) → s = 0) : Mono (toComponents i) := by
  refine ⟨fun a b hab ↦ ?_⟩
  ext U m
  rw [← sub_eq_zero]
  refine hinj U (show Γ(X, U) from a.app U m - b.app U m) fun j ↦ ?_
  have h1 : a ≫ toDirectImage (i j) = b ≫ toDirectImage (i j) := by
    rw [← toComponents_π i j, ← Category.assoc, hab, Category.assoc]
  have h2 := congr($(congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U) h1) m)
  refine (map_sub ((i j).app U).hom _ _).trans (sub_eq_zero.mpr ?_)
  exact h2

variable [∀ j, IsClosedImmersion (i j)] [∀ j, IsIntegral (Y j)]

/-- Let `X` be locally of finite type over `k` and of Krull dimension at most one. A morphism from
the direct image of the structure sheaf of a component, an integral closed subscheme, that kills the
multiples of a nonzero function has finite-dimensional image on the sections over an affine open
subset. -/
private theorem finiteDimensional_range [LocallyOfFiniteType f] (hdim : topologicalKrullDim X ≤ 1)
    {U : X.Opens} (hU : IsAffineOpen U) (j : J) (b : Γ(X, U))
    (hb : Nonempty ((i j) ⁻¹ᵁ U) → (i j).app U b ≠ 0) {M : X.Modules}
    (ψ : (Scheme.Modules.pushforward (i j)).obj (structureModule (Y j)) ⟶ M)
    (hψ : ∀ c : Γ(Y j, (i j) ⁻¹ᵁ U),
      ψ.app U (show Γ(Y j, (i j) ⁻¹ᵁ U) from (i j).app U b * c) = 0) :
    FiniteDimensional k (LinearMap.range (appLinear f ψ U)) := by
  let A := Γ(Y j, (i j) ⁻¹ᵁ U)
  let _ : Algebra k A := (((i j).app U).hom.comp (scalarMap f U)).toAlgebra
  let ψ' : A →ₗ[k] LocalSections f M U := appLinear f ψ U
  change FiniteDimensional k (LinearMap.range ψ')
  by_cases hne : Nonempty ((i j) ⁻¹ᵁ U)
  · have hW : IsAffineOpen ((i j) ⁻¹ᵁ U) := hU.preimage (i j)
    have : Algebra.FiniteType k A := by
      have h1 : (scalarMap f U).FiniteType := by
        have h2 := f.finiteType_appLE (isAffineOpen_top _) hU (by simp)
        have h3 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
          RingHom.FiniteType.of_surjective _
            (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2
        exact h2.comp h3
      exact (RingHom.FiniteType.of_surjective _ ((i j).app_surjective U hU)).comp h1
    have : Ring.KrullDimLE 1 A := by
      rw [Ring.krullDimLE_iff, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      exact ((hW.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le).trans
        (i j).isClosedEmbedding.isInducing.topologicalKrullDim_le).trans hdim
    have := finite_quotient_span (k := k) (hb hne)
    have hle : (Ideal.span {(i j).app U b}).restrictScalars k ≤ LinearMap.ker ψ' := by
      intro x hx
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
      exact hψ c
    have h1 : LinearMap.range ψ' =
        LinearMap.range (((Ideal.span {(i j).app U b}).restrictScalars k).liftQ ψ' hle) :=
      (Submodule.range_liftQ _ _ _).symm
    rw [h1]
    have : Module.Finite k (A ⧸ (Ideal.span {(i j).app U b}).restrictScalars k) := this
    infer_instance
  · have : Subsingleton A :=
      ⟨fun s t ↦ TopCat.Presheaf.section_ext (Y j).sheaf ((i j) ⁻¹ᵁ U) s t
        fun x hx ↦ absurd ⟨⟨x, hx⟩⟩ hne⟩
    have h1 : LinearMap.range ψ' = ⊥ := by
      rw [LinearMap.range_eq_bot]
      ext x
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    rw [h1]
    infer_instance

variable [Finite J]

/-- Let `X` be locally of finite type over `k` and of Krull dimension at most one, with finitely
many components, integral closed subschemes such that the morphism from `𝒪_X` to the direct sum of
the direct images of their structure sheaves is a monomorphism. Suppose that over every affine open
subset there is, for each component, a function that vanishes on the other components and, if this
component meets the open subset, not on this one. Then the cokernel of this morphism has
finite-dimensional sections over affine open subsets. -/
private theorem finiteDimensional_cokernel_sections [LocallyOfFiniteType f]
    (hdim : topologicalKrullDim X ≤ 1) (hinj : Mono (toComponents i))
    (hsep : ∀ U : X.Opens, IsAffineOpen U → ∀ j, ∃ b : Γ(X, U), (∀ l ≠ j, (i l).app U b = 0) ∧
      (Nonempty ((i j) ⁻¹ᵁ U) → (i j).app U b ≠ 0)) {U : X.Opens} (hU : IsAffineOpen U) :
    FiniteDimensional k (LocalSections f (cokernel (toComponents i)) U) := by
  classical
  have := Fintype.ofFinite J
  let L : J → X.Modules := fun j ↦ (Scheme.Modules.pushforward (i j)).obj (structureModule (Y j))
  let φ : structureModule X ⟶ ⨁ L := toComponents i
  let g : ⨁ L ⟶ cokernel φ := cokernel.π φ
  let S : ShortComplex X.Modules := ShortComplex.mk φ g (cokernel.condition φ)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel φ)
      mono_f := hinj
      epi_g := inferInstanceAs (Epi (cokernel.π φ)) }
  have hsurj : Function.Surjective (g.app U) :=
    MathlibExt.AlgebraicGeometry.SectionExt.surjective_of_van hS
      (MathlibExt.AlgebraicGeometry.AffineVanishing.acy_of_isAffineOpen (structureModule X)
        (isQuasicoherent_structureModule X) hU 1 le_rfl)
  have htotal : ∀ p : Γ(⨁ L, U), p = ∑ j, (biproduct.ι L j).app U ((biproduct.π L j).app U p) := by
    intro p
    let ev : (⨁ L ⟶ ⨁ L) →+ Γ(⨁ L, U) := AddMonoidHom.mk' (fun φ ↦ φ.app U p) fun _ _ ↦ rfl
    have h1 := congrArg ev (biproduct.total (f := L))
    rw [map_sum] at h1
    exact h1.symm
  let ψ : ∀ j, L j ⟶ cokernel φ := fun j ↦ biproduct.ι L j ≫ g
  have hψ : ∀ j, FiniteDimensional k (LinearMap.range (appLinear f (ψ j) U)) := by
    intro j
    obtain ⟨b, hb, hb'⟩ := hsep U hU j
    refine finiteDimensional_range f i hdim hU j b hb' (ψ j) fun c ↦ ?_
    obtain ⟨c, rfl⟩ := (i j).app_surjective U hU c
    have h1 : φ.app U (show Γ(X, U) from b * c) =
        (biproduct.ι L j).app U ((toDirectImage (i j)).app U (show Γ(X, U) from b * c)) := by
      rw [htotal (φ.app U (show Γ(X, U) from b * c)), Finset.sum_eq_single j]
      · have h2 := congr($(congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U) (toComponents_π i j))
          (show Γ(X, U) from b * c))
        exact congrArg ((biproduct.ι L j).app U) h2
      · intro l _ hl
        have h2 := congr($(congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U) (toComponents_π i l))
          (show Γ(X, U) from b * c))
        have h3 : (i l).app U (b * c) = 0 := by rw [map_mul, hb l hl, zero_mul]
        exact (congrArg ((biproduct.ι L l).app U) (h2.trans h3)).trans (map_zero _)
      · exact fun h ↦ absurd (Finset.mem_univ j) h
    rw [← map_mul]
    refine (congrArg (g.app U) h1.symm).trans ?_
    exact congr($(congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U) (cokernel.condition φ))
      (show Γ(X, U) from b * c))
  have htop : (⊤ : Submodule k (LocalSections f (cokernel φ) U)) =
      ⨆ j, LinearMap.range (appLinear f (ψ j) U) := by
    refine (top_unique fun q _ ↦ ?_).symm
    obtain ⟨p, rfl⟩ := hsurj q
    rw [htotal p, map_sum]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.mem_iSup_of_mem j ⟨(biproduct.π L j).app U p, rfl⟩
  have h1 : FiniteDimensional k (⊤ : Submodule k (LocalSections f (cokernel φ) U)) := by
    rw [htop]
    infer_instance
  exact Module.finite_def.mpr (Module.Finite.iff_fg.mp h1)

private theorem finiteDimensional_cohomology_one_of_components [LocallyOfFiniteType f]
    [IsSeparated f] [IsNoetherian X] (hdim : topologicalKrullDim X ≤ 1)
    (hinj : Mono (toComponents i))
    (hsep : ∀ U : X.Opens, IsAffineOpen U → ∀ j, ∃ b : Γ(X, U), (∀ l ≠ j, (i l).app U b = 0) ∧
      (Nonempty ((i j) ⁻¹ᵁ U) → (i j).app U b ≠ 0)) :
    FiniteDimensional k (cohomology f (structureModule X) 1) := by
  classical
  have := Fintype.ofFinite J
  let L : J → X.Modules := fun j ↦ (Scheme.Modules.pushforward (i j)).obj (structureModule (Y j))
  let φ : structureModule X ⟶ ⨁ L := toComponents i
  let S : ShortComplex X.Modules := ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel φ)
      mono_f := hinj
      epi_g := inferInstanceAs (Epi (cokernel.π φ)) }
  let G := sectionsFunctor f
  obtain ⟨d, w₁, w₂, -, h₂⟩ := G.exists_connecting_rightDerived S hS
  -- the global sections of the cokernel are finite-dimensional
  have hQ : FiniteDimensional k ((G.rightDerived 0).obj S.X₃) := by
    have : FiniteDimensional k (G.obj S.X₃) := finiteDimensional_sections_of_affine f _ fun U hU ↦
      finiteDimensional_cokernel_sections f i hdim hinj hsep hU
    exact Module.Finite.equiv (G.rightDerivedZeroIsoSelf.app S.X₃).toLinearEquiv.symm
  -- the first cohomology of the direct sum is finite-dimensional
  have hP : FiniteDimensional k ((G.rightDerived 1).obj S.X₂) := by
    have h1 : ∀ j, FiniteDimensional k ((G.rightDerived 1).obj (L j)) := fun j ↦ by
      refine finiteDimensional_cohomology_one_pushforward (i j) f (structureModule (Y j)) ?_
      have : IsNoetherian (Y j) :=
        { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (i j)
          toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (i j) }
      exact finiteDimensional_cohomology_one_structureModule_of_isIntegral
        ((i j).isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hdim)
    have h2 : (G.rightDerived 1).Additive :=
      CategoryTheory.DerivedLinear.rightDerived_additive G 1
    have htop : (⊤ : Submodule k ((G.rightDerived 1).obj (⨁ L))) =
        ⨆ j, LinearMap.range ((G.rightDerived 1).map (biproduct.ι L j)).hom := by
      refine (top_unique fun x _ ↦ ?_).symm
      let ev : (⨁ L ⟶ ⨁ L) →+ (G.rightDerived 1).obj (⨁ L) :=
        AddMonoidHom.mk' (fun φ ↦ (G.rightDerived 1).map φ x) fun φ ψ ↦ by
          rw [Functor.map_add]
          rfl
      have h3 : ev (𝟙 _) = x := by
        change (G.rightDerived 1).map (𝟙 _) x = x
        rw [CategoryTheory.Functor.map_id]
        rfl
      rw [← h3, ← biproduct.total, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.mem_iSup_of_mem j
        ⟨(G.rightDerived 1).map (biproduct.π L j) x, ?_⟩
      change _ = (G.rightDerived 1).map (biproduct.π L j ≫ biproduct.ι L j) x
      rw [Functor.map_comp]
      rfl
    have h4 : FiniteDimensional k (⊤ : Submodule k ((G.rightDerived 1).obj (⨁ L))) := by
      rw [htop]
      infer_instance
    exact Module.finite_def.mpr (Module.Finite.iff_fg.mp h4)
  -- the long exact sequence
  let T := ((G.rightDerived 1).map S.f).hom
  have hker : LinearMap.range d.hom = LinearMap.ker T :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp h₂
  have h1 : Module.Finite k (LinearMap.ker T) := by
    rw [← hker]
    infer_instance
  have h2 : Module.Finite k ((G.rightDerived 1).obj S.X₁ ⧸ LinearMap.ker T) :=
    Module.Finite.equiv T.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker T)

end Components

/-- Let `X` be a reduced Noetherian scheme, separated and of finite type over a field `k` and of
Krull dimension at most one. Then `H¹(X, 𝒪_X)` is finite-dimensional over `k`. -/
theorem finiteDimensional_cohomology_one_structureModule [IsSeparated f] [LocallyOfFiniteType f]
    [IsNoetherian X] [IsReduced X] (hdim : topologicalKrullDim X ≤ 1) :
    FiniteDimensional k (cohomology f (structureModule X) 1) := by
  let J := irreducibleComponents X
  have hJ : Finite J := NoetherianSpace.finite_irreducibleComponents.to_subtype
  let Z : J → Closeds X := fun j ↦ ⟨j.1, isClosed_of_mem_irreducibleComponents j.1 j.2⟩
  let Y : J → Scheme.{u} := fun j ↦ (Scheme.IdealSheafData.vanishingIdeal (Z j)).subscheme
  let i : ∀ j, Y j ⟶ X := fun j ↦ (Scheme.IdealSheafData.vanishingIdeal (Z j)).subschemeι
  have hi : ∀ j, IsClosedImmersion (i j) := fun j ↦ inferInstance
  have hrange : ∀ j, Set.range (i j) = j.1 := fun j ↦
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal (Z j)
  have hred : ∀ j, IsReduced (Y j) := fun j ↦
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal (Z j)
  have hirr : ∀ j, IrreducibleSpace (Y j) := fun j ↦ Subtype.irreducibleSpace j.2.1
  have hint : ∀ j, IsIntegral (Y j) := fun j ↦ isIntegral_of_irreducibleSpace_of_isReduced (Y j)
  -- the generic points of the components
  have hgen : ∀ j, closure {i j (genericPoint (Y j))} = j.1 := fun j ↦ by
    have h1 := (genericPoint_spec (Y j)).image (i j).continuous
    rw [Set.image_univ, hrange, (isClosed_of_mem_irreducibleComponents j.1 j.2).closure_eq] at h1
    exact h1
  refine finiteDimensional_cohomology_one_of_components f i hdim (mono_toComponents i ?_) ?_
  · intro U s hs
    rw [← basicOpen_eq_bot_iff]
    refine bot_unique fun x hx ↦ ?_
    let j : J := ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
    obtain ⟨y, hy⟩ : x ∈ Set.range (i j) := by
      rw [hrange]
      exact mem_irreducibleComponent
    have h1 : y ∈ (Y j).basicOpen ((i j).app U s) := by
      rw [← Scheme.preimage_basicOpen]
      change i j y ∈ X.basicOpen s
      rwa [hy]
    rw [hs j, Scheme.basicOpen_zero] at h1
    exact h1.elim
  · intro U hU j
    by_cases hne : Nonempty ((i j) ⁻¹ᵁ U)
    · have hηU : i j (genericPoint (Y j)) ∈ U :=
        ((genericPoint_spec (Y j)).mem_open_set_iff ((i j) ⁻¹ᵁ U).isOpen).mpr
          (by simpa using hne)
      let V : X.Opens := ⟨⋂ l ∈ {l : J | l ≠ j}, (Set.range (i l))ᶜ,
        (Set.toFinite _).isOpen_biInter fun l _ ↦
          (i l).isClosedEmbedding.isClosed_range.isOpen_compl⟩
      have hηV : i j (genericPoint (Y j)) ∈ V := by
        refine Set.mem_iInter₂.mpr fun l hl hη ↦ hl (Subtype.ext ?_)
        rw [hrange] at hη
        have h1 : j.1 ⊆ l.1 := by
          rw [← hgen j]
          exact closure_minimal (Set.singleton_subset_iff.mpr hη)
            (isClosed_of_mem_irreducibleComponents l.1 l.2)
        exact (h1.antisymm (j.2.2 l.2.1 h1)).symm
      obtain ⟨b, hbV, hb⟩ := hU.exists_basicOpen_le ⟨_, hηV⟩ hηU
      refine ⟨b, fun l hl ↦ ?_, fun _ h0 ↦ ?_⟩
      · rw [← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen]
        exact bot_unique fun y hy ↦ Set.mem_iInter₂.mp (hbV hy) l hl ⟨y, rfl⟩
      · have h1 : genericPoint (Y j) ∈ (Y j).basicOpen ((i j).app U b) := by
          rw [← Scheme.preimage_basicOpen]
          exact hb
        rw [h0, Scheme.basicOpen_zero] at h1
        exact h1.elim
    · exact ⟨0, fun l _ ↦ map_zero _, fun h ↦ absurd h hne⟩

end Reduced

end CurveAdeles
