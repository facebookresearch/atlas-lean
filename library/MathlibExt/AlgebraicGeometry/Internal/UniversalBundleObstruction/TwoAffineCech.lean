/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.OrderedAffineCover.Cech
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.TwoAffineCohomologyVanishing

@[expose] public noncomputable section

/-!
# First cohomology on a union of two affine open sets

On a scheme over a field covered by two affine open sets, the first cohomology of a
quasi-coherent module is the cokernel of the difference of restrictions from the sections over
the two open sets to the sections over their intersection.
-/

namespace MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open _root_.MathlibExt.AlgebraicGeometry.SectionExt
open _root_.MathlibExt.AlgebraicGeometry.AffineVanishing
open _root_.MathlibExt.AlgebraicGeometry.FlasqueModules

open Opposite (op)

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

-- The sections of `M` over `W` as a `k`-module.
abbrev sectionsK (M : X.Modules) (W : X.Opens) : ModuleCat.{u} k :=
  (ModuleCat.restrictScalars (@algebraMap k Γ(X, W) _ _ (f.sectionsAlgebra W))).obj
    (M.val.obj (op W))

-- Restriction of sections is `k`-linear.
def resK (M : X.Modules) {W W' : X.Opens} (h : W' ≤ W) : sectionsK f M W ⟶ sectionsK f M W' :=
  ModuleCat.ofHom (X := sectionsK f M W) (Y := sectionsK f M W')
    { toFun := fun m ↦ M.presheaf.map (homOfLE h).op m
      map_add' := fun a b ↦ map_add _ a b
      map_smul' := fun c m ↦ by
        change M.presheaf.map _ (((@algebraMap k Γ(X, W) _ _ (f.sectionsAlgebra W)) c) • m) =
          ((@algebraMap k Γ(X, W') _ _ (f.sectionsAlgebra W')) c) • M.presheaf.map (homOfLE h).op m
        refine (Scheme.Modules.map_smul M (homOfLE h)
          ((@algebraMap k Γ(X, W) _ _ (f.sectionsAlgebra W)) c) m).trans ?_
        congr 1
        change (X.presheaf.map _ ≫ X.presheaf.map _).hom _ = _
        rw [← Functor.map_comp]
        rfl }

-- The Čech differential `(a, b) ↦ a|_{U ⊓ V} - b|_{U ⊓ V}`.
def cechMap (M : X.Modules) (U V : X.Opens) :
    (sectionsK f M U × sectionsK f M V) →ₗ[k] sectionsK f M (U ⊓ V) :=
  (resK f M inf_le_left).hom.coprod (-(resK f M inf_le_right).hom)

-- A morphism of sheaves of modules on sections, as a `k`-linear map.
private def appK {M N : X.Modules} (φ : M ⟶ N) (W : X.Opens) : sectionsK f M W ⟶ sectionsK f N W :=
  ModuleCat.ofHom (X := sectionsK f M W) (Y := sectionsK f N W)
    { toFun := fun m ↦ φ.app W m
      map_add' := fun a b ↦ map_add _ a b
      map_smul' := fun c m ↦ Scheme.Modules.Hom.app_smul φ
        ((@algebraMap k Γ(X, W) _ _ (f.sectionsAlgebra W)) c) m }

private theorem appK_resK {M N : X.Modules} (φ : M ⟶ N) {W W' : X.Opens}
    (h : W' ≤ W) (m : sectionsK f M W) :
    (appK f φ W') ((resK f M h) m) = (resK f N h) ((appK f φ W) m) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) m

private theorem resK_resK (M : X.Modules) {W W' W'' : X.Opens} (h : W' ≤ W) (h' : W'' ≤ W')
    (m : sectionsK f M W) :
    (resK f M h') ((resK f M h) m) = (resK f M (h'.trans h)) m := by
  exact (ConcreteCategory.congr_hom (M.presheaf.map_comp (homOfLE h).op (homOfLE h').op) m).symm

-- Section formula for the difference of restrictions to the overlap.
theorem cechMap_apply (M : X.Modules) (U V : X.Opens) (a : sectionsK f M U)
    (b : sectionsK f M V) :
    cechMap f M U V (a, b) = (resK f M inf_le_left) a - (resK f M inf_le_right) b := by
  simp [cechMap, sub_eq_add_neg]

-- **Čech description of the quotient.** For a quasi-coherent `M` on a union of two affine open
-- sets, and the embedding `M → I → Q` of `M` in an injective module, the cokernel of the global
-- sections `I(X) → Q(X)` is the Čech cokernel of `M`.
private theorem nonempty_quot_equiv_cech (M : X.Modules)
    (hM : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) M) {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤) :
    Nonempty ((sectionsK f (injSC M).X₃ ⊤ ⧸ LinearMap.range (appK f (injSC M).g ⊤).hom) ≃ₗ[k]
      (sectionsK f M (U ⊓ V) ⧸ LinearMap.range (cechMap f M U V))) := by
  classical
  have hS := injSC_shortExact M
  let I := (injSC M).X₂
  let Q := (injSC M).X₃
  let ι : M ⟶ I := (injSC M).f
  let π : I ⟶ Q := (injSC M).g
  have hmono : Mono ι := hS.mono_f
  have hsurjW {W : X.Opens} (hW : IsAffineOpen W) : Function.Surjective (appK f π W) :=
    surjective_of_van hS (acy_of_isAffineOpen M hM hW 1 le_rfl)
  obtain ⟨σU, hσU⟩ := (appK f π U).hom.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hsurjW hU))
  obtain ⟨σV, hσV⟩ := (appK f π V).hom.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hsurjW hV))
  have hσU' : ∀ q, appK f π U (σU q) = q := fun q ↦ congrArg (fun φ ↦ φ q) hσU
  have hσV' : ∀ q, appK f π V (σV q) = q := fun q ↦ congrArg (fun φ ↦ φ q) hσV
  let d : sectionsK f Q ⊤ →ₗ[k] sectionsK f I (U ⊓ V) :=
    (resK f I inf_le_left).hom ∘ₗ σU ∘ₗ (resK f Q le_top).hom -
      (resK f I inf_le_right).hom ∘ₗ σV ∘ₗ (resK f Q le_top).hom
  have hd : ∀ q, appK f π (U ⊓ V) (d q) = 0 := by
    intro q
    simp only [d, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    erw [appK_resK, appK_resK, hσU', hσV', resK_resK, resK_resK]
    exact sub_self _
  let ιK := (appK f ι (U ⊓ V)).hom
  have hinj : Function.Injective ιK := SectionExt.injective_app_of_mono ι (U ⊓ V)
  have hex : ∀ {W : X.Opens} (i : sectionsK f I W), appK f π W i = 0 →
      ∃ m, appK f ι W m = i := fun i hi ↦
    Scheme.Modules.exists_app_eq_of_shortExact hS _ i hi
  have hdrange : ∀ q, d q ∈ LinearMap.range ιK := fun q ↦ hex (d q) (hd q)
  let μ : sectionsK f Q ⊤ →ₗ[k] sectionsK f M (U ⊓ V) :=
    (LinearEquiv.ofInjective ιK hinj).symm.toLinearMap ∘ₗ (d.codRestrict _ hdrange)
  have hμ : ∀ q, ιK (μ q) = d q := fun q ↦ by
    simp only [μ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact congrArg Subtype.val ((LinearEquiv.ofInjective ιK hinj).apply_symm_apply _)
  let Ψ := (LinearMap.range (cechMap f M U V)).mkQ ∘ₗ μ
  have hπι : ∀ {W : X.Opens} (m : sectionsK f M W), appK f π W (appK f ι W m) = 0 := by
    intro W m
    change ((injSC M).f ≫ (injSC M).g).app W m = 0
    rw [(injSC M).zero]
    rfl
  have hglue : ∀ (N : X.Modules) (a : sectionsK f N U) (b : sectionsK f N V),
      resK f N inf_le_left a = resK f N inf_le_right b →
      ∃ c : sectionsK f N ⊤, resK f N le_top c = a ∧ resK f N le_top c = b :=
    fun N a b h ↦ exists_glue_two N hUV a b h
  have hext : ∀ (N : X.Modules) (c c' : sectionsK f N ⊤), resK f N (le_top : U ≤ ⊤) c =
      resK f N (le_top : U ≤ ⊤) c' → resK f N (le_top : V ≤ ⊤) c = resK f N (le_top : V ≤ ⊤) c' →
      c = c' := fun N c c' h1 h2 ↦
    TopCat.Sheaf.eq_of_locally_eq₂ (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab.{u} X)
      (homOfLE (le_top : U ≤ ⊤)) (homOfLE (le_top : V ≤ ⊤)) hUV.ge c c' h1 h2
  have hsurj : Function.Surjective Ψ := by
    intro y
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨iV, hiV⟩ : ∃ iV : sectionsK f I V, resK f I inf_le_right iV = ιK m :=
      flq_of_injective I (inf_le_right : U ⊓ V ≤ V) (ιK m)
    obtain ⟨q, hqU, hqV⟩ := hglue Q 0 (appK f π V iV) (by
      rw [map_zero]
      erw [← appK_resK]
      rw [hiV]
      exact (hπι m).symm)
    obtain ⟨mV, hmV⟩ := hex (σV (appK f π V iV) - iV) (by
      rw [map_sub, hσV', sub_self])
    refine ⟨-q, ?_⟩
    have h1 : ιK (μ q) = ιK (-(m + resK f M inf_le_right mV)) := by
      rw [hμ]
      simp only [d, LinearMap.sub_apply, LinearMap.comp_apply]
      erw [hqU, hqV]
      rw [map_zero, map_zero, zero_sub, map_neg, map_add]
      congr 1
      rw [show σV (appK f π V iV) = iV + appK f ι V mV from by rw [hmV]; abel]
      rw [map_add]
      erw [← appK_resK]
      rw [hiV]
    have h2 := hinj h1
    simp only [Ψ, LinearMap.comp_apply, map_neg, h2, Submodule.mkQ_apply]
    rw [neg_neg, Submodule.Quotient.eq]
    refine ⟨(0, -mV), ?_⟩
    rw [cechMap_apply, map_zero, map_neg]
    abel
  have hker : LinearMap.ker Ψ = LinearMap.range (appK f π ⊤).hom := by
    ext q
    constructor
    · intro hq
      have hq' : μ q ∈ LinearMap.range (cechMap f M U V) :=
        (Submodule.Quotient.mk_eq_zero _).mp hq
      obtain ⟨⟨a, b⟩, hab⟩ := hq'
      rw [cechMap_apply] at hab
      have h1 : resK f I inf_le_left (σU (resK f Q le_top q) - appK f ι U a) =
          resK f I inf_le_right (σV (resK f Q le_top q) - appK f ι V b) := by
        have h2 := congrArg ιK hab
        rw [hμ, map_sub] at h2
        erw [appK_resK, appK_resK] at h2
        simp only [d, LinearMap.sub_apply, LinearMap.comp_apply] at h2
        rw [map_sub, map_sub]
        rw [sub_eq_sub_iff_sub_eq_sub]
        exact h2.symm
      obtain ⟨i, hiU, hiV⟩ := hglue I _ _ h1
      refine ⟨i, hext Q _ _ ?_ ?_⟩
      · erw [← appK_resK, hiU]
        rw [map_sub, hσU', hπι, sub_zero]
      · erw [← appK_resK, hiV]
        rw [map_sub, hσV', hπι, sub_zero]
    · rintro ⟨i, rfl⟩
      obtain ⟨a, ha⟩ := hex (σU (resK f Q le_top (appK f π ⊤ i)) - resK f I le_top i) (by
        rw [map_sub, hσU']
        erw [appK_resK]
        exact sub_self _)
      obtain ⟨b, hb⟩ := hex (σV (resK f Q le_top (appK f π ⊤ i)) - resK f I le_top i) (by
        rw [map_sub, hσV']
        erw [appK_resK]
        exact sub_self _)
      simp only [LinearMap.mem_ker, Ψ, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      refine ⟨(a, b), hinj ?_⟩
      rw [cechMap_apply, hμ, map_sub]
      erw [appK_resK, appK_resK, ha, hb]
      simp only [d, LinearMap.sub_apply, LinearMap.comp_apply]
      rw [map_sub, map_sub, resK_resK, resK_resK]
      abel
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (Ψ.quotKerEquivOfSurjective hsurj)⟩

-- The actions of `k` on global sections via `globalScalarMap` and `sectionsAlgebra` agree.
private def sectionsFunctorEquiv
    (M : X.Modules) : (sectionsFunctor f).obj M ≃ₗ[k] sectionsK f M ⊤ where
  toFun m := m
  invFun m := m
  map_add' _ _ := rfl
  map_smul' c m := by
    change globalScalarMap f c • (show Γ(M, ⊤) from m) =
      (X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op (globalScalarMap f c)) •
        (show Γ(M, ⊤) from m)
    congr 1
    rw [show (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id]
    rfl
  left_inv _ := rfl
  right_inv _ := rfl

-- **First cohomology on two affine charts.** For a quasi-coherent module `M` on a scheme over a
-- field covered by two affine open sets, `H¹(X, M)` is the Čech cokernel of
-- `M(U) × M(V) → M(U ⊓ V)`.
theorem nonempty_cohomology_one_equiv_cech (M : X.Modules)
    (hM : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) M) {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤) :
    Nonempty (cohomology f M 1 ≃ₗ[k]
      (sectionsK f M (U ⊓ V) ⧸ LinearMap.range (cechMap f M U V))) := by
  let G := sectionsFunctor f
  have hS := injSC_shortExact M
  obtain ⟨e₁⟩ := G.nonempty_rightDerived_one_equiv_of_isZero _ hS
    (G.isZero_rightDerived_obj_injective_succ 0 (injSC M).X₂)
  obtain ⟨e₂⟩ := nonempty_quot_equiv_cech f M hM hU hV hUV
  have hrange : (LinearMap.range (G.map (injSC M).g).hom).map
      (sectionsFunctorEquiv f (injSC M).X₃).toLinearMap =
        LinearMap.range (appK f (injSC M).g ⊤).hom := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨e₁.trans ((Submodule.Quotient.equiv _ _ (sectionsFunctorEquiv f (injSC M).X₃) hrange).trans
    e₂)⟩

end MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus.Internal
