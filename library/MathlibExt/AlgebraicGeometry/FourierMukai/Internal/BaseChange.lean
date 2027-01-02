/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import MathlibExt.AlgebraicGeometry.FourierMukai.Internal.AffineModels

/-!
# Flat base change on complexes

Consider a cartesian square of schemes with sides `q : T' ⟶ T`, `p' : T' ⟶ V'`, `p : T ⟶ V` and
`v : V' ⟶ V`, where `p` is quasi-compact and quasi-separated, and K-injective complexes `I` and `J`
with injective terms and quasi-coherent cohomology on `T` and `T'`, related by a quasi-isomorphism
`j : q^* I ⟶ J`.

* Let `V₀` and `V₁ ⊆ v⁻¹(V₀)` be affine open subsets of `V` and `V'` such that the induced ring map
  `Γ(V, V₀) ⟶ Γ(V', V₁)` is flat. The extension of scalars along this map of the complex of sections
  of `I` over `p⁻¹(V₀)` is quasi-isomorphic to the complex of sections of `J` over `p'⁻¹(V₁)`
  (`quasiIso_baseChange`).
* The sections of `p_* I` over an affine open subset are an affine model of `p_* I`
  (`isModel_push`).
* If `v` is flat, the base change morphism `v^* p_* I ⟶ p'_* J` is a quasi-isomorphism
  (`quasiIso_bcC`). The base change morphism is natural (`bcC_naturality`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
  HomologicalComplex

universe u

namespace MathlibExt.AlgebraicGeometry.FourierMukai.Internal

open PullbackSections FlatBaseChange DerivedAdjunction FlasqueModules
open KernelComparison (PC)

noncomputable section

section SectionsOverPreimages

section Preimage

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {D : Type*} [Category* D] [Abelian D]

/-- The Mayer–Vietoris property of the restriction of a presheaf along inverse images. -/
private lemma isMV_preimage {F : (Y.Opens)ᵒᵖ ⥤ CochainComplex D ℤ} (hF : IsMV F) :
    IsMV ((Opens.map f.base).op ⋙ F) := by
  intro U₁ U₂ U₁₂ U h₁₂ hU
  exact hF (f ⁻¹ᵁ U₁) (f ⁻¹ᵁ U₂) (f ⁻¹ᵁ U₁₂) (f ⁻¹ᵁ U) (by rw [h₁₂]; rfl) (by rw [hU]; rfl)

end Preimage

variable {T V T' V' : Scheme.{u}} {q : T' ⟶ T} {p' : T' ⟶ V'} {p : T ⟶ V} {v : V' ⟶ V}
  (H : IsPullback q p' p v) {V₀ : V.Opens} {V₁ : V'.Opens} (hV : IsAffineOpen V₀)
  (hV' : IsAffineOpen V₁) (hv : V₁ ≤ v ⁻¹ᵁ V₀)
  {I : CochainComplex T.Modules ℤ} {J : CochainComplex T'.Modules ℤ} (j : (PC q).obj I ⟶ J)

include H hv in
private lemma cut_le (U : T.Opens) : q ⁻¹ᵁ U ⊓ p' ⁻¹ᵁ V₁ ≤ q ⁻¹ᵁ (U ⊓ p ⁻¹ᵁ V₀) := by
  change _ ≤ q ⁻¹ᵁ U ⊓ q ⁻¹ᵁ (p ⁻¹ᵁ V₀)
  refine le_inf inf_le_left (inf_le_right.trans ?_)
  have h1 : (q ≫ p) ⁻¹ᵁ V₀ = (p' ≫ v) ⁻¹ᵁ V₀ := by rw [H.w]
  exact (p'.preimage_mono hv).trans h1.ge

/-- The ring homomorphisms from the base to the functions on the open subsets form a commutative
square. -/
private lemma cut_comm (U : T.Opens) :
    rφ (p.app V₀) U ≫ q.appLE (U ⊓ p ⁻¹ᵁ V₀) (q ⁻¹ᵁ U ⊓ p' ⁻¹ᵁ V₁) (cut_le H hv U) =
      v.appLE V₀ V₁ hv ≫ rφ (p'.app V₁) (q ⁻¹ᵁ U) := by
  have h1 : rφ (p.app V₀) U = p.appLE V₀ (U ⊓ p ⁻¹ᵁ V₀) inf_le_right := rfl
  have h2 : rφ (p'.app V₁) (q ⁻¹ᵁ U) = p'.appLE V₁ (q ⁻¹ᵁ U ⊓ p' ⁻¹ᵁ V₁) inf_le_right := rfl
  rw [h1, h2, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  simp only [H.w]

/-- Sections of `J` over the inverse images of the open subsets of `p⁻¹(V₀)`. -/
private abbrev Gbc (q : T' ⟶ T) (p' : T' ⟶ V') (V₁ : V'.Opens) (J : CochainComplex T'.Modules ℤ) :
    (T.Opens)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} Γ(V', V₁)) ℤ :=
  (Opens.map q.base).op ⋙ secC (p'.app V₁) J

/-- The pullback of sections, before extension of scalars. -/
private def βbc : secC (p.app V₀) I ⟶ Gbc q p' V₁ J ⋙
    (ModuleCat.restrictScalars (v.appLE V₀ V₁ hv).hom).mapHomologicalComplex
      (ComplexShape.up ℤ) where
  app U := (NatTrans.mapHomologicalComplex (pullM q (cut_le H hv U.unop) (rφ (p.app V₀) U.unop)
      (rφ (p'.app V₁) (q ⁻¹ᵁ U.unop)) (v.appLE V₀ V₁ hv) (cut_comm H hv U.unop))
        (ComplexShape.up ℤ)).app I ≫
    ((ModuleCat.restrictScalars (v.appLE V₀ V₁ hv).hom).mapHomologicalComplex _).map
      (((secM (q ⁻¹ᵁ U.unop ⊓ p' ⁻¹ᵁ V₁) (rφ (p'.app V₁)
        (q ⁻¹ᵁ U.unop))).mapHomologicalComplex _).map j)
  naturality U U' i := by
    ext n x
    let h' := cut_le H hv U'.unop
    let i' : q ⁻¹ᵁ U'.unop ⊓ p' ⁻¹ᵁ V₁ ≤ q ⁻¹ᵁ U.unop ⊓ p' ⁻¹ᵁ V₁ :=
      inf_le_inf_right _ (q.preimage_mono i.unop.le)
    have h1 := pull_res q (cut_le H hv U.unop) h' (inf_le_inf_right _ i.unop.le) i' (I.X n) x
    have h2 := congr($((j.f n).mapPresheaf.naturality (homOfLE i').op)
      (pull q (cut_le H hv U.unop) (I.X n) x))
    exact (congrArg ((j.f n).app _) h1.symm).trans h2

/-- **The base change map on sections.** -/
private def αbc : secC (p.app V₀) I ⋙ extC (v.appLE V₀ V₁ hv) ⟶ Gbc q p' V₁ J :=
  Functor.whiskerRight (βbc H hv j) (extC (v.appLE V₀ V₁ hv)) ≫
    Functor.whiskerLeft (Gbc q p' V₁ J)
      (adjC (ModuleCat.extendRestrictScalarsAdj (v.appLE V₀ V₁ hv).hom)).counit

private lemma αbc_apply (U : (T.Opens)ᵒᵖ) (n : ℤ) (x : Γ(I.X n, U.unop ⊓ p ⁻¹ᵁ V₀)) :
    ((αbc H hv j).app U).f n (oneT (v.appLE V₀ V₁ hv) (((secC (p.app V₀) I).obj U).X n) x) =
      (j.f n).app _ (pull q (cut_le H hv U.unop) (I.X n) x) := by
  let φ := v.appLE V₀ V₁ hv
  let N := ((secC (p.app V₀) I).obj U).X n
  let M := ((Gbc q p' V₁ J).obj U).X n
  let b : N ⟶ (ModuleCat.restrictScalars φ.hom).obj M := ((βbc H hv j).app U).f n
  exact (congrArg ((ModuleCat.extendRestrictScalarsAdj φ.hom).counit.app M)
    (ModuleCat.ExtendScalars.map_tmul φ.hom b 1 x)).trans
      (ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul φ.hom M _)

include H hv in
private lemma cut_eq (U : T.Opens) :
    q ⁻¹ᵁ U ⊓ p' ⁻¹ᵁ V₁ = q ⁻¹ᵁ (U ⊓ p ⁻¹ᵁ V₀) ⊓ p' ⁻¹ᵁ V₁ :=
  le_antisymm (le_inf (cut_le H hv U) inf_le_right)
    (inf_le_inf_right _ (q.preimage_mono inf_le_left))

include H hV hV' hv in
private lemma isAffineOpen_cut {U : T.Opens} (hU : IsAffineOpen (U ⊓ p ⁻¹ᵁ V₀)) :
    IsAffineOpen (q ⁻¹ᵁ U ⊓ p' ⁻¹ᵁ V₁) := by
  have : IsAffine _ := hU
  have : IsAffine _ := hV
  have : IsAffine _ := hV'
  exact .of_isIso (Scheme.Hom.isPullback_resLE H (US := V₀) (UT := V₁) (UX := U ⊓ p ⁻¹ᵁ V₀) hv
    inf_le_right (UY := q ⁻¹ᵁ U ⊓ p' ⁻¹ᵁ V₁) (cut_eq H hv U)).isoPullback.hom

include hV hV' in
private lemma isPushout_cut {U : T.Opens} (hU : IsAffineOpen (U ⊓ p ⁻¹ᵁ V₀)) :
    IsPushout (v.appLE V₀ V₁ hv) (rφ (p.app V₀) U) (rφ (p'.app V₁) (q ⁻¹ᵁ U))
      (q.appLE (U ⊓ p ⁻¹ᵁ V₀) (q ⁻¹ᵁ U ⊓ p' ⁻¹ᵁ V₁) (cut_le H hv U)) := by
  have h1 := isIso_pushoutSection_of_isAffineOpen H (US := V₀) (UT := V₁) (UX := U ⊓ p ⁻¹ᵁ V₀) hv
    inf_le_right (UY := q ⁻¹ᵁ U ⊓ p' ⁻¹ᵁ V₁) (cut_eq H hv U) hV hV' hU
  exact ((isIso_pushoutSection_iff H hv inf_le_right (cut_eq H hv U)).1 h1).flip

private lemma flat_of_isPushout {A B A' B' : CommRingCat.{u}} {a : A ⟶ A'} {b : A ⟶ B} {c : A' ⟶ B'}
    {d : B ⟶ B'} (h : IsPushout a b c d) (ha : a.hom.Flat) : d.hom.Flat := by
  algebraize [a.hom, b.hom, c.hom, d.hom, (a ≫ c).hom]
  have t1 : IsScalarTower A A' B' := .of_algebraMap_eq' rfl
  have t2 : IsScalarTower A B B' := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  have h1 : Algebra.IsPushout A A' B B' := CommRingCat.isPushout_iff_isPushout.1 h
  have h2 : Algebra.IsPushout A B A' B' := h1.symm
  exact Module.Flat.of_linearEquiv (Algebra.IsPushout.equiv A B A' B').symm.toLinearEquiv

/-- Extension of scalars along a flat homomorphism preserves short exact sequences of complexes. -/
private lemma shortExact_extC {A B : CommRingCat.{u}} (φ : A ⟶ B) (hφ : φ.hom.Flat)
    {S : ShortComplex (CochainComplex (ModuleCat.{u} A) ℤ)} (hS : S.ShortExact) :
    (S.map (extC φ)).ShortExact := by
  have h1 : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} φ.hom) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hφ
  rw [shortExact_iff_degreewise_shortExact] at hS ⊢
  intro n
  exact (hS n).map_of_exact (ModuleCat.extendScalars.{u, u, u} φ.hom)

variable [QuasiCompact p] [QuasiSeparated p] [I.IsKInjective] [∀ n, Injective (I.X n)]
  [J.IsKInjective] [∀ n, Injective (J.X n)] (hI : QCoh I) (hJ : QCoh J) [QuasiIso j]
  (hφ : (v.appLE V₀ V₁ hv).hom.Flat)

omit [QuasiCompact p] [QuasiSeparated p] in
include hV hV' hI hJ hφ in
private lemma quasiIso_αbc_affine {U : T.Opens} (hU : IsAffineOpen (U ⊓ p ⁻¹ᵁ V₀)) :
    QuasiIso ((αbc H hv j).app (op U)) := by
  have hU' := isAffineOpen_cut H hV hV' hv hU
  have hP := isPushout_cut H hV hV' hv hU
  let U₁ := U ⊓ p ⁻¹ᵁ V₀
  let U₂ := q ⁻¹ᵁ U ⊓ p' ⁻¹ᵁ V₁
  let d := q.appLE U₁ U₂ (cut_le H hv U)
  let c := rφ (p'.app V₁) (q ⁻¹ᵁ U)
  have hd : d.hom.Flat := flat_of_isPushout hP hφ
  let γ : (extC d).obj ((secMC U₁).obj I) ⟶ (secMC U₂).obj J :=
    extM q (cut_le H hv U) (𝟙 ((secMC U₁).obj I)) ≫ (secMC U₂).map j
  have h1 : IsModel hU' γ := ((isModel_id hU I hI).pullback q hU' (cut_le H hv U) hd).comp_right j
  have h2 : QuasiIso γ := h1.quasiIso (isModel_id hU' J hJ) γ (𝟙 J) (by
    rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id])
  have h3 := isIso_bcMap hP
  let E := (NatTrans.mapHomologicalComplex (bcMap hP.w) (ComplexShape.up ℤ)).app ((secMC U₁).obj I)
  have h4 : IsIso E := by
    let e := NatIso.mapHomologicalComplex (asIso (bcMap hP.w)) (ComplexShape.up ℤ)
    exact inferInstanceAs (IsIso (e.hom.app ((secMC U₁).obj I)))
  let r := (ModuleCat.restrictScalars.{u, u, u} c.hom).mapHomologicalComplex (ComplexShape.up ℤ)
  have h5 : (αbc H hv j).app (op U) = E ≫ r.map γ := by
    ext n : 1
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    refine (αbc_apply H hv j (op U) n x).trans ?_
    have h6 : E.f n (oneT (v.appLE V₀ V₁ hv) _ x) = oneT d ((secM U₁ (𝟙 _)).obj (I.X n)) x :=
      bcMap_oneT hP.w ((secM U₁ (𝟙 _)).obj (I.X n)) x
    refine Eq.trans ?_ (congrArg (γ.f n) h6).symm
    refine (congrArg ((j.f n).app U₂) ?_).symm
    exact extM_f_oneT q (cut_le H hv U) (𝟙 ((secMC U₁).obj I)) n x
  have h6 : QuasiIso (r.map γ) := inferInstance
  have h7 : QuasiIso E := inferInstance
  rw [h5]
  exact quasiIso_comp E (r.map γ)

include hV hV' hI hJ hφ in
/-- **Flat base change for complexes of sections.** Consider a cartesian square of schemes with
sides `q : T' ⟶ T`, `p' : T' ⟶ V'`, `p : T ⟶ V` and `v : V' ⟶ V`, where `p` is quasi-compact and
quasi-separated. Let `V₀` and `V₁ ⊆ v⁻¹(V₀)` be affine open subsets of `V` and `V'` such that
`Γ(V', V₁)` is flat over `Γ(V, V₀)`, let `I` and `J` be K-injective complexes with injective terms
of module sheaves on `T` and `T'` with quasi-coherent cohomology, and let `j` be a quasi-isomorphism
from `q^* I` to `J`. The base change map from the extension of scalars of `Γ(p⁻¹(V₀), I)` to
`Γ(p'⁻¹(V₁), J)` is a quasi-isomorphism. -/
private theorem quasiIso_baseChange : QuasiIso ((αbc H hv j).app (op (p ⁻¹ᵁ V₀))) := by
  refine quasiIso_of_isMV (W := p ⁻¹ᵁ V₀) ?_ ?_ (αbc H hv j) (fun U hU hUW => ?_) le_rfl ?_ ?_
  · exact IsMV.comp (isMV_secC _ I fun _ => flq_of_injective _) (extC (v.appLE V₀ V₁ hv))
      fun S hS => shortExact_extC _ hφ hS
  · exact isMV_preimage q (isMV_secC _ J fun _ => flq_of_injective _)
  · exact quasiIso_αbc_affine H hV hV' hv j hI hJ hφ (by rwa [inf_eq_left.2 hUW])
  · exact QuasiCompact.isCompact_preimage _ V₀.2 hV.isCompact
  · exact p.isQuasiSeparated_preimage hV.isQuasiSeparated

/-- The direct image of complexes of module sheaves. -/
abbrev pushC {X Y : Scheme.{u}} (f : X ⟶ Y) :
    CochainComplex X.Modules ℤ ⥤ CochainComplex Y.Modules ℤ :=
  (Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The restriction of sections to an equal open subset. -/
def resEq {X Y : Scheme.{u}} (f : X ⟶ Y) (W : Y.Opens) {W' : X.Opens} (e : W' = f ⁻¹ᵁ W)
    (ψ : Γ(Y, W) ⟶ Γ(X, W')) (hψ : f.app W ≫ X.presheaf.map (homOfLE e.le).op = ψ) :
    Scheme.Modules.pushforward f ⋙ secM W (𝟙 _) ⟶ secM W' ψ where
  app F := (secRes e.le (f.app W) ψ hψ).app F
  naturality _ _ g := (secRes e.le (f.app W) ψ hψ).naturality g

/-- The restriction of sections to an equal open subset is an isomorphism. -/
lemma isIso_resEq {X Y : Scheme.{u}} (f : X ⟶ Y) (W : Y.Opens) {W' : X.Opens} (e : W' = f ⁻¹ᵁ W)
    (ψ : Γ(Y, W) ⟶ Γ(X, W')) (hψ : f.app W ≫ X.presheaf.map (homOfLE e.le).op = ψ) :
    IsIso (resEq f W e ψ hψ) := by
  have h1 : ∀ F, IsIso ((resEq f W e ψ hψ).app F) := fun F => by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    have h2 : IsIso (homOfLE e.le) := ⟨homOfLE e.ge, rfl, rfl⟩
    have h3 : IsIso (F.presheaf.map (homOfLE e.le).op) := inferInstance
    exact ConcreteCategory.bijective_of_isIso (F.presheaf.map (homOfLE e.le).op)
  exact NatIso.isIso_of_isIso_app _

omit [QuasiCompact p] [QuasiSeparated p] in
include H hv in
private lemma preimage_le : p' ⁻¹ᵁ V₁ ≤ q ⁻¹ᵁ (p ⁻¹ᵁ V₀) := by
  have h1 : (q ≫ p) ⁻¹ᵁ V₀ = (p' ≫ v) ⁻¹ᵁ V₀ := by rw [H.w]
  exact (p'.preimage_mono hv).trans h1.ge

include hV hV' hI hJ hφ in
/-- **Flat base change for the sections of direct images.** In the situation of
`quasiIso_baseChange`, a morphism from the extension of scalars of `Γ(V₀, p_* I)` to `Γ(V₁, p'_* J)`
is a quasi-isomorphism if it is given by the pullback of sections along `q` followed by `j`. -/
private theorem quasiIso_of_eq_baseChange
    (α : (extC (v.appLE V₀ V₁ hv)).obj ((secMC V₀).obj ((pushC p).obj I)) ⟶
      (secMC V₁).obj ((pushC p').obj J))
    (hα : ∀ (n : ℤ) (x : Γ(I.X n, p ⁻¹ᵁ V₀)),
      α.f n (oneT (v.appLE V₀ V₁ hv) (((secMC V₀).obj ((pushC p).obj I)).X n) x) =
        (j.f n).app (p' ⁻¹ᵁ V₁) (pull q (preimage_le H hv) (I.X n) x)) : QuasiIso α := by
  let φ := v.appLE V₀ V₁ hv
  let U := p ⁻¹ᵁ V₀
  have e₁ : U ⊓ U = p ⁻¹ᵁ V₀ := inf_idem _
  have e₂ : q ⁻¹ᵁ U ⊓ p' ⁻¹ᵁ V₁ = p' ⁻¹ᵁ V₁ := inf_eq_right.2 (preimage_le H hv)
  let r₁ := (NatTrans.mapHomologicalComplex (resEq p V₀ e₁ (rφ (p.app V₀) U) rfl)
    (ComplexShape.up ℤ)).app I
  let r₂ := (NatTrans.mapHomologicalComplex (resEq p' V₁ e₂ (rφ (p'.app V₁) (q ⁻¹ᵁ U)) rfl)
    (ComplexShape.up ℤ)).app J
  have i₁ : IsIso r₁ := by
    have := isIso_resEq p V₀ e₁ (rφ (p.app V₀) U) rfl
    exact inferInstanceAs (IsIso ((NatIso.mapHomologicalComplex
      (asIso (resEq p V₀ e₁ (rφ (p.app V₀) U) rfl)) (ComplexShape.up ℤ)).hom.app I))
  have i₂ : IsIso r₂ := by
    have := isIso_resEq p' V₁ e₂ (rφ (p'.app V₁) (q ⁻¹ᵁ U)) rfl
    exact inferInstanceAs (IsIso ((NatIso.mapHomologicalComplex
      (asIso (resEq p' V₁ e₂ (rφ (p'.app V₁) (q ⁻¹ᵁ U)) rfl)) (ComplexShape.up ℤ)).hom.app J))
  have h1 : (extC φ).map r₁ ≫ (αbc H hv j).app (op U) = α ≫ r₂ := by
    ext n : 1
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    let y : Γ(I.X n, U ⊓ U) := (I.X n).presheaf.map (homOfLE e₁.le).op x
    have h2 : ((extC φ).map r₁).f n (oneT φ _ x) =
        oneT φ (((secC (p.app V₀) I).obj (op U)).X n) y :=
          ModuleCat.ExtendScalars.map_tmul φ.hom (r₁.f n) 1 x
    refine (congrArg (((αbc H hv j).app (op U)).f n) h2).trans ?_
    refine (αbc_apply H hv j (op U) n y).trans ?_
    have h3 := pull_res q (preimage_le H hv) (cut_le H hv U) e₁.le e₂.le (I.X n) x
    have h4 := congr($((j.f n).mapPresheaf.naturality (homOfLE e₂.le).op)
      (pull q (preimage_le H hv) (I.X n) x))
    refine (congrArg ((j.f n).app _) h3.symm).trans (h4.trans ?_)
    exact (congrArg ((J.X n).presheaf.map (homOfLE e₂.le).op) (hα n x)).symm
  have h2 : QuasiIso ((αbc H hv j).app (op U)) := quasiIso_baseChange H hV hV' hv j hI hJ hφ
  have h4 : QuasiIso ((extC φ).map r₁) := inferInstance
  have h3 : QuasiIso (α ≫ r₂) := by
    rw [← h1]
    exact @quasiIso_comp _ _ _ _ _ _ _ _ ((extC φ).map r₁) ((αbc H hv j).app (op U)) _ _ _ h4 h2
  exact quasiIso_of_comp_right α r₂

end SectionsOverPreimages

section PushforwardModel

/-- The pullback along the identity. -/
private def idIso (X : Scheme.{u}) : Scheme.Modules.pullback (𝟙 X) ≅ 𝟭 X.Modules :=
  Adjunction.leftAdjointUniq (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X))
    (Adjunction.id.ofNatIsoRight (Scheme.Modules.pushforwardId X).symm)

/-- The pullback along the identity on pulled back sections. -/
private lemma idIso_pull {X : Scheme.{u}} {U U' : X.Opens} (h : U' ≤ (𝟙 X) ⁻¹ᵁ U) (h' : U' ≤ U)
    (F : X.Modules) (x : Γ(F, U)) :
    ((idIso X).hom.app F).app U' (pull (𝟙 X) h F x) = F.presheaf.map (homOfLE h').op x := by
  let e := (idIso X).hom.app F
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X))
    (Adjunction.id.ofNatIsoRight (Scheme.Modules.pushforwardId X).symm) F
  rw [unit_ofNatIsoRight] at h1
  have h3 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c U) h1) x)
  have h4 := congr($(e.mapPresheaf.naturality (homOfLE h).op)
    (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app F).app U x))
  exact h4.trans (congrArg (F.presheaf.map (homOfLE h').op) h3)

section Localization

variable {V : Scheme.{u}} {V₀ : V.Opens} (hV : IsAffineOpen V₀) (f : Γ(V, V₀))

/-- The basic open subset of the affine chart. -/
private abbrev Wb : (Spec Γ(V, V₀)).Opens := PrimeSpectrum.basicOpen f

private lemma basicOpen_le_preimage : Wb f ≤ hV.fromSpec ⁻¹ᵁ V.basicOpen f :=
  (hV.fromSpec_preimage_basicOpen f).ge

/-- The functions on the basic open subset of a scheme and of its affine chart. -/
private abbrev ψb : Γ(V, V.basicOpen f) ⟶ Γ(Spec Γ(V, V₀), Wb f) :=
  hV.fromSpec.appLE (V.basicOpen f) (Wb f) (basicOpen_le_preimage hV f)

private lemma basicOpen_le_id : V.basicOpen f ≤ (𝟙 V) ⁻¹ᵁ V₀ := V.basicOpen_le f

/-- The restriction of functions to a basic open subset. -/
private abbrev φb : Γ(V, V₀) ⟶ Γ(V, V.basicOpen f) :=
  Scheme.Hom.appLE (𝟙 V) V₀ (V.basicOpen f) (basicOpen_le_id f)

private lemma φb_eq : φb f = V.presheaf.map (homOfLE (V.basicOpen_le f)).op := by
  rw [φb, Scheme.Hom.appLE, Scheme.Hom.id_app]
  exact Category.id_comp _

private lemma φb_ψb : φb f ≫ ψb hV f = (Scheme.ΓSpecIso Γ(V, V₀)).inv ≫
    (Spec Γ(V, V₀)).presheaf.map (Wb f).leTop.op := by
  rw [φb, ψb, Scheme.Hom.appLE_comp_appLE]
  simp only [Category.comp_id]
  rw [Scheme.Hom.appLE, hV.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  rfl

/-- The sections over a basic open subset of the sheaf associated to a module. -/
private def sb : ModuleCat.extendScalars (φb f).hom ⟶
    tilde.functor Γ(V, V₀) ⋙ secM (Wb f) (ψb hV f) where
  app N := ((ModuleCat.extendRestrictScalarsAdj (φb f).hom).homEquiv _ _).symm
    (ModuleCat.ofHom (X := N) (Y := (ModuleCat.restrictScalars (φb f).hom).obj
      (ModuleCat.of Γ(V, V.basicOpen f) (SecT (Wb f) (ψb hV f)
        ((tilde.functor Γ(V, V₀)).obj N))))
      { toFun := fun y => tilde.toOpen N (Wb f) y
        map_add' := fun x y => map_add (tilde.toOpen N (Wb f)).hom x y
        map_smul' := fun c x => by
          refine (map_smul (tilde.toOpen N (Wb f)).hom c x).trans ?_
          refine (Scheme.Modules.smul_Spec_def (M := (tilde.functor Γ(V, V₀)).obj N) c _).trans ?_
          exact congrArg (fun r : Γ(Spec Γ(V, V₀), Wb f) =>
            r • (show Γ((tilde.functor Γ(V, V₀)).obj N, Wb f) from tilde.toOpen N (Wb f) x))
              congr($(φb_ψb hV f) c).symm })
  naturality N N' g := by
    refine ((ModuleCat.extendRestrictScalarsAdj (φb f).hom).homEquiv_naturality_left_symm
      _ _).symm.trans (Eq.trans ?_
        ((ModuleCat.extendRestrictScalarsAdj (φb f).hom).homEquiv_naturality_right_symm _ _))
    refine congrArg _ ?_
    ext x
    exact congr($(tilde.toOpen_map_app g (Wb f)) x).symm

private lemma sb_oneT (N : ModuleCat.{u} Γ(V, V₀)) (y : N) :
    (sb hV f).app N (oneT (φb f) N y) = tilde.toOpen N (Wb f) y := by
  have h1 := ((ModuleCat.extendRestrictScalarsAdj (φb f).hom).homEquiv_unit
    (f := (sb hV f).app N)).symm.trans (Equiv.apply_symm_apply _ _)
  exact congr($h1 y)

private instance isIso_sb : IsIso (sb hV f) := by
  have h1 : ∀ N, IsIso ((sb hV f).app N) := by
    intro N
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    let M := SecT (Wb f) (ψb hV f) ((tilde.functor Γ(V, V₀)).obj N)
    let _ : Module Γ(V, V₀) M := Module.compHom M (φb f).hom
    have t1 : IsScalarTower Γ(V, V₀) Γ(V, V.basicOpen f) M := ⟨fun r s m => by
      have h1 : r • s = φb f r * s := congrArg (· * s) congr($(φb_eq f) r).symm
      rw [h1, mul_smul]
      rfl⟩
    let e : Γ((tilde.functor Γ(V, V₀)).obj N, Wb f) ≃ₗ[Γ(V, V₀)] M :=
      { AddEquiv.refl _ with
        map_smul' := fun c z => by
          refine (Scheme.Modules.smul_Spec_def (M := (tilde.functor Γ(V, V₀)).obj N) c _).trans ?_
          exact congrArg (fun r : Γ(Spec Γ(V, V₀), Wb f) => r • z) congr($(φb_ψb hV f) c).symm }
    let l : N →ₗ[Γ(V, V₀)] M := e.toLinearMap ∘ₗ (tilde.toOpen N (Wb f)).hom
    have h2 : IsLocalizedModule.Away f l :=
      .of_linearEquiv (.powers f) (tilde.toOpen N (Wb f)).hom e
    have h3 : IsLocalization.Away f Γ(V, V.basicOpen f) := hV.isLocalization_basicOpen f
    have h4 : IsBaseChange Γ(V, V.basicOpen f) l :=
      IsLocalizedModule.isBaseChange (.powers f) Γ(V, V.basicOpen f) l
    refine bijective_of_isBaseChange (φb f) N ((secM (Wb f) (ψb hV f)).obj
      ((tilde.functor Γ(V, V₀)).obj N)) ((sb hV f).app N) (l := l) ?_ fun y => sb_oneT hV f N y
    exact h4
  exact NatIso.isIso_of_isIso_app _

/-- The sections over a basic open subset and over the corresponding open subset of the affine
chart. -/
private def tb : secM (V.basicOpen f) (𝟙 _) ⟶
    Scheme.Modules.pullback hV.fromSpec ⋙ secM (Wb f) (ψb hV f) where
  app F := ModuleCat.ofHom (X := SecT (V.basicOpen f) (𝟙 Γ(V, V.basicOpen f)) F)
    (Y := SecT (Wb f) (ψb hV f) ((Scheme.Modules.pullback hV.fromSpec).obj F))
    { toFun := fun x => pull hV.fromSpec (basicOpen_le_preimage hV f) F x
      map_add' := fun x y => map_add (pull hV.fromSpec (basicOpen_le_preimage hV f) F) x y
      map_smul' := fun c x => pull_smul hV.fromSpec (basicOpen_le_preimage hV f) F c x }
  naturality F G g := by
    ext x
    exact (pull_naturality hV.fromSpec (basicOpen_le_preimage hV f) g x).symm

private instance isIso_tb : IsIso (tb hV f) := by
  have : ∀ F, IsIso ((tb hV f).app F) := fun F =>
    (ConcreteCategory.isIso_iff_bijective _).2 (pull_bijective_openImmersion hV.fromSpec
      (basicOpen_le_preimage hV f) (hV.fromSpec_image_basicOpen f) F)
  exact NatIso.isIso_of_isIso_app _

/-- The restriction of sections to a basic open subset. -/
private def rb : secM V₀ (𝟙 _) ⟶
    secM (V.basicOpen f) (𝟙 _) ⋙ ModuleCat.restrictScalars (φb f).hom where
  app F := ModuleCat.ofHom (X := SecT V₀ (𝟙 Γ(V, V₀)) F)
    (Y := (ModuleCat.restrictScalars (φb f).hom).obj
      (ModuleCat.of Γ(V, V.basicOpen f) (SecT (V.basicOpen f) (𝟙 Γ(V, V.basicOpen f)) F)))
    { toFun := fun x => F.presheaf.map (homOfLE (V.basicOpen_le f)).op x
      map_add' := fun x y => map_add (F.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom x y
      map_smul' := fun c x => by
        refine (Scheme.Modules.map_smul F (homOfLE (V.basicOpen_le f)) c x).trans ?_
        exact congrArg (fun r : Γ(V, V.basicOpen f) =>
          r • F.presheaf.map (homOfLE (V.basicOpen_le f)).op x) congr($(φb_eq f) c).symm }
  naturality F G g := by
    ext x
    exact congr($(g.mapPresheaf.naturality (homOfLE (V.basicOpen_le f)).op) x).symm

/-- The morphism to the affine chart on sections over a basic open subset. -/
private lemma theta₀_toOpen_basicOpen {M : ModuleCat.{u} Γ(V, V₀)} {A : V.Modules}
    (m : M ⟶ (secM V₀ (𝟙 _)).obj A) (y : M) :
    (theta₀ hV m).app (Wb f) (tilde.toOpen M (Wb f) y) =
      pull hV.fromSpec (basicOpen_le_preimage hV f) A
        (A.presheaf.map (homOfLE (V.basicOpen_le f)).op (m y)) := by
  let G := (tilde.functor Γ(V, V₀)).obj M
  have h1 := congr($((theta₀ hV m).mapPresheaf.naturality (Wb f).leTop.op)
    (show Γ(G, ⊤) from tilde.toOpen M ⊤ y))
  have h2 : G.presheaf.map (Wb f).leTop.op (show Γ(G, ⊤) from tilde.toOpen M ⊤ y) =
      tilde.toOpen M (Wb f) y := congr($(tilde.toOpen_res M ⊤ (Wb f) (Wb f).leTop) y)
  refine (congrArg ((theta₀ hV m).app (Wb f)) h2).symm.trans (h1.trans ?_)
  refine (congrArg _ (theta₀_toOpen hV m y)).trans ?_
  exact pull_res hV.fromSpec hV.fromSpec_preimage_self.ge (basicOpen_le_preimage hV f)
    (V.basicOpen_le f) (Wb f).leTop.le A (m y)

/-- The restriction to a basic open subset, extended to an extension of scalars. -/
private def rbE (E : CochainComplex V.Modules ℤ) :
    (extC (φb f)).obj ((secMC V₀).obj E) ⟶ (secMC (V.basicOpen f)).obj E :=
  extDesc (φb f) ((NatTrans.mapHomologicalComplex (rb f) (ComplexShape.up ℤ)).app E)

private lemma rbE_oneT (E : CochainComplex V.Modules ℤ) (n : ℤ) (y : Γ(E.X n, V₀)) :
    (rbE f E).f n (oneT (φb f) (((secMC V₀).obj E).X n) y) =
      (E.X n).presheaf.map (homOfLE (V.basicOpen_le f)).op y := by
  have h1 := extDesc_f_oneT (φb f) (N := (secMC V₀).obj E) (M := (secMC (V.basicOpen f)).obj E)
    ((NatTrans.mapHomologicalComplex (rb f) (ComplexShape.up ℤ)).app E) n y
  exact h1

/-- The map `sb`, on complexes. -/
private def sbC (M : CochainComplex (ModuleCat.{u} Γ(V, V₀)) ℤ) : (extC (φb f)).obj M ⟶
    ((secM (Wb f) (ψb hV f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj ((tildeC _).obj M) :=
  (NatIso.mapHomologicalComplex (asIso (sb hV f)) (ComplexShape.up ℤ)).hom.app M

/-- The map `tb`, on complexes. -/
private def tbC (E : CochainComplex V.Modules ℤ) : (secMC (V.basicOpen f)).obj E ⟶
    ((secM (Wb f) (ψb hV f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj ((chartC hV).obj E) :=
  (NatIso.mapHomologicalComplex (asIso (tb hV f)) (ComplexShape.up ℤ)).hom.app E

private instance isIso_sbC (M : CochainComplex (ModuleCat.{u} Γ(V, V₀)) ℤ) :
    IsIso (sbC hV f M) := by
  rw [sbC]
  infer_instance

private instance isIso_tbC (E : CochainComplex V.Modules ℤ) : IsIso (tbC hV f E) := by
  rw [tbC]
  infer_instance

private lemma sbC_comp (E : CochainComplex V.Modules ℤ) :
    sbC hV f _ ≫ ((secM (Wb f) (ψb hV f)).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (theta hV (𝟙 ((secMC V₀).obj E))) = rbE f E ≫ tbC hV f E := by
  ext n : 1
  apply ModuleCat.ExtendScalars.hom_ext
  intro y
  have h1 : (rbE f E ≫ tbC hV f E).f n (oneT (φb f) (((secMC V₀).obj E).X n) y) =
      pull hV.fromSpec (basicOpen_le_preimage hV f) (E.X n)
        ((E.X n).presheaf.map (homOfLE (V.basicOpen_le f)).op y) :=
    congrArg (pull hV.fromSpec (basicOpen_le_preimage hV f) (E.X n)) (rbE_oneT f E n y)
  refine Eq.trans ?_ h1.symm
  refine Eq.trans ?_ (theta₀_toOpen_basicOpen hV f (𝟙 ((secM V₀ (𝟙 _)).obj (E.X n))) y)
  exact congrArg ((theta₀ hV (𝟙 ((secM V₀ (𝟙 _)).obj (E.X n)))).app (Wb f))
    (sb_oneT hV f ((secM V₀ (𝟙 _)).obj (E.X n)) y)

end Localization

variable {T V : Scheme.{u}} (p : T ⟶ V) [QuasiCompact p] [QuasiSeparated p] {V₀ : V.Opens}
  (hV : IsAffineOpen V₀)

include hV in
/-- Sections of a direct image over a basic open subset are obtained by localization. -/
private lemma quasiIso_rbE_push (J : CochainComplex T.Modules ℤ) [J.IsKInjective]
    [∀ n, Injective (J.X n)] (hJ : QCoh J) (f : Γ(V, V₀)) : QuasiIso (rbE f ((pushC p).obj J)) := by
  have H : IsPullback (𝟙 T) p p (𝟙 V) := IsPullback.of_horiz_isIso ⟨by simp⟩
  let j : (PC (𝟙 T)).obj J ⟶ J :=
    (NatIso.mapHomologicalComplex (idIso T) (ComplexShape.up ℤ)).hom.app J
  refine quasiIso_of_eq_baseChange H hV (hV.basicOpen f) (basicOpen_le_id f) j hJ hJ
    (Scheme.Hom.flat_appLE (𝟙 V) hV (hV.basicOpen f) (basicOpen_le_id f)) _ fun n y => ?_
  refine (rbE_oneT f ((pushC p).obj J) n y).trans ?_
  exact (idIso_pull _ (p.preimage_mono (V.basicOpen_le f)) (J.X n) y).symm

/-- For `p` qcqs and K-injective `J` of injectives with `QCoh J`, `Γ(V₀, p_* J)` models `p_* J`. -/
theorem isModel_push (J : CochainComplex T.Modules ℤ) [J.IsKInjective] [∀ n, Injective (J.X n)]
    (hJ : QCoh J) : IsModel hV (𝟙 ((secMC V₀).obj ((pushC p).obj J))) := by
  apply quasiIso_of_sections
  intro U x hx
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hfU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx U.2
  refine ⟨Wb f, hfU, hxf, Γ(V, V.basicOpen f), ψb hV f, ?_⟩
  have h0 := quasiIso_rbE_push p hV J hJ f
  have h2 : QuasiIso (sbC hV f _ ≫ ((secM (Wb f) (ψb hV f)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (theta hV (𝟙 ((secMC V₀).obj ((pushC p).obj J))))) := by
    rw [sbC_comp]
    infer_instance
  exact quasiIso_of_comp_left (sbC hV f _) _

end PushforwardModel

section BaseChangeComplexes

/-- The transpose `f^* F ⟶ G` of a morphism `F ⟶ f_* G`, on pulled back sections. -/
lemma homEquiv_symm_pull {X Y : Scheme.{u}} (f : X ⟶ Y) {F : Y.Modules} {G : X.Modules}
    (b : F ⟶ (Scheme.Modules.pushforward f).obj G) {W : Y.Opens} {U : X.Opens} (h : U ≤ f ⁻¹ᵁ W)
    (x : Γ(F, W)) :
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv F G).symm b).app U (pull f h F x) =
      G.presheaf.map (homOfLE h).op (b.app W x) := by
  let g := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv F G).symm b
  have h1 : (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F ≫
      (Scheme.Modules.pushforward f).map g = b :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_unit (f := g)).symm.trans
      (Equiv.apply_symm_apply _ _)
  have h2 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c W) h1) x)
  have h3 := congr($(g.mapPresheaf.naturality (homOfLE h).op)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app W x))
  exact h3.trans (congrArg (G.presheaf.map (homOfLE h).op) h2)

/-- The adjunction between pullback and direct image of complexes of module sheaves. -/
abbrev pullPushC {X Y : Scheme.{u}} (f : X ⟶ Y) : PC f ⊣ pushC f :=
  adjC (Scheme.Modules.pullbackPushforwardAdjunction f)

private lemma homEquivC_symm_pull {X Y : Scheme.{u}} (f : X ⟶ Y) {F : CochainComplex Y.Modules ℤ}
    {G : CochainComplex X.Modules ℤ} (b : F ⟶ (pushC f).obj G) {W : Y.Opens} {U : X.Opens}
    (h : U ≤ f ⁻¹ᵁ W) (n : ℤ) (x : Γ(F.X n, W)) :
    ((((pullPushC f).homEquiv F G).symm b).f n).app U (pull f h (F.X n) x) =
      (G.X n).presheaf.map (homOfLE h).op ((b.f n).app W x) := by
  have h1 : (((pullPushC f).homEquiv F G).symm b).f n =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv (F.X n) (G.X n)).symm (b.f n) := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    rfl
  rw [h1]
  exact homEquiv_symm_pull f (b.f n) h x

variable {T V T' V' : Scheme.{u}} {q : T' ⟶ T} {p' : T' ⟶ V'} {p : T ⟶ V} {v : V' ⟶ V}
  (H : IsPullback q p' p v)
  {I : CochainComplex T.Modules ℤ} {J : CochainComplex T'.Modules ℤ} (j : (PC q).obj I ⟶ J)

/-- The morphism from `p_* I` to `v_* p'_* J` that corresponds to the base change morphism. -/
private def bcD : (pushC p).obj I ⟶ (pushC v).obj ((pushC p').obj J) :=
  (pushC p).map ((pullPushC q).homEquiv _ _ j) ≫
    (NatTrans.mapHomologicalComplex (pushIso p q p' v H.w).inv (ComplexShape.up ℤ)).app J

/-- The base change morphism `v^* p_* I ⟶ p'_* J` given by a morphism `q^* I ⟶ J`. -/
@[no_expose]
def bcC : (PC v).obj ((pushC p).obj I) ⟶ (pushC p').obj J :=
  ((pullPushC v).homEquiv _ _).symm (bcD H j)

/-- The base change morphism on pulled back sections. -/
private lemma bcC_pull {W : V.Opens} {U : V'.Opens} (h : U ≤ v ⁻¹ᵁ W)
    (h' : p' ⁻¹ᵁ U ≤ q ⁻¹ᵁ (p ⁻¹ᵁ W)) (n : ℤ) (x : Γ(I.X n, p ⁻¹ᵁ W)) :
    ((bcC H j).f n).app U (pull v h (((pushC p).obj I).X n) x) =
      (j.f n).app (p' ⁻¹ᵁ U) (pull q h' (I.X n) x) := by
  refine (homEquivC_symm_pull v (bcD H j) h n x).trans ?_
  have e : p' ⁻¹ᵁ (v ⁻¹ᵁ W) ≤ q ⁻¹ᵁ (p ⁻¹ᵁ W) := by
    have h1 : (q ≫ p) ⁻¹ᵁ W = (p' ≫ v) ⁻¹ᵁ W := by rw [H.w]
    exact h1.ge
  let y : Γ(((PC q).obj I).X n, q ⁻¹ᵁ (p ⁻¹ᵁ W)) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app (I.X n)).app (p ⁻¹ᵁ W) x
  have h1 : ((bcD H j).f n).app W x =
      (J.X n).presheaf.map (homOfLE e).op ((j.f n).app (q ⁻¹ᵁ (p ⁻¹ᵁ W)) y) := by
    have h2 : ((pullPushC q).homEquiv _ _ j).f n =
        (Scheme.Modules.pullbackPushforwardAdjunction q).unit.app (I.X n) ≫
          (Scheme.Modules.pushforward q).map (j.f n) := by
      rw [Adjunction.homEquiv_unit]
      rfl
    have h3 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c (p ⁻¹ᵁ W)) h2) x)
    exact congrArg ((J.X n).presheaf.map (homOfLE e).op) h3
  have h4 := congr($((j.f n).mapPresheaf.naturality (homOfLE h').op) y)
  refine (congrArg (((pushC p').obj J).X n |>.presheaf.map (homOfLE h).op) h1).trans ?_
  refine Eq.trans ?_ h4.symm
  exact (congr($((J.X n).presheaf.map_comp (homOfLE e).op
    (homOfLE (p'.preimage_mono h)).op) ((j.f n).app (q ⁻¹ᵁ (p ⁻¹ᵁ W)) y))).symm

/-- The base change morphism is natural in the complexes `I` and `J`. -/
lemma bcC_naturality {I' : CochainComplex T.Modules ℤ} {J' : CochainComplex T'.Modules ℤ}
    (j' : (PC q).obj I' ⟶ J') (f : I ⟶ I') (h : J ⟶ J')
    (w : (PC q).map f ≫ j' = j ≫ h) :
    (PC v).map ((pushC p).map f) ≫ bcC H j' = bcC H j ≫ (pushC p').map h := by
  rw [bcC, bcC, ← Adjunction.homEquiv_naturality_left_symm,
    ← Adjunction.homEquiv_naturality_right_symm]
  refine congrArg _ ?_
  have h1 : f ≫ (pullPushC q).homEquiv _ _ j' = (pullPushC q).homEquiv _ _ j ≫ (pushC q).map h := by
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right, w]
  have h2 := (NatTrans.mapHomologicalComplex (pushIso p q p' v H.w).inv
    (ComplexShape.up ℤ)).naturality h
  rw [bcD, bcD, ← Category.assoc, ← Functor.map_comp, h1, Functor.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg ((pushC p).map ((pullPushC q).homEquiv _ _ j) ≫ ·) h2

variable [QuasiCompact p] [QuasiSeparated p] [Flat v] [I.IsKInjective] [∀ n, Injective (I.X n)]
  [J.IsKInjective] [∀ n, Injective (J.X n)] (hI : QCoh I) (hJ : QCoh J) [QuasiIso j]

include hI hJ in
/-- `bcC H j` is a quasi-isomorphism for `v` flat, `p` qcqs and `I`, `J`, `j` as in the overview. -/
theorem quasiIso_bcC : QuasiIso (bcC H j) := by
  have hp₁ : QuasiCompact p' := MorphismProperty.of_isPullback H inferInstance
  have hp₂ : QuasiSeparated p' := MorphismProperty.of_isPullback H inferInstance
  apply quasiIso_of_chart
  intro y
  obtain ⟨_, ⟨V₀, hV, rfl⟩, hy, -⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (v y)) isOpen_univ
  obtain ⟨_, ⟨V₁, hV', rfl⟩, hy', hv⟩ :=
    V'.isBasis_affineOpens.exists_subset_of_mem_open (show y ∈ v ⁻¹ᵁ V₀ from hy) (v ⁻¹ᵁ V₀).2
  refine ⟨V₁, hV', hy', ?_⟩
  have hφ : (v.appLE V₀ V₁ hv).hom.Flat := v.flat_appLE hV hV' hv
  have h1 := (isModel_push p hV I hI).pullback v hV' hv hφ
  have h2 := isModel_push p' hV' J hJ
  let u := extM v hv (𝟙 ((secMC V₀).obj ((pushC p).obj I))) ≫ (secMC V₁).map (bcC H j)
  have h3 : QuasiIso u := by
    refine quasiIso_of_eq_baseChange H hV hV' hv j hI hJ hφ u fun n x => ?_
    refine Eq.trans ?_ (bcC_pull H j hv (preimage_le H hv) n x)
    exact congrArg (((bcC H j).f n).app V₁)
      (extM_f_oneT v hv (𝟙 ((secMC V₀).obj ((pushC p).obj I))) n x)
  exact h1.quasiIso_chart h2 u (bcC H j) (Category.comp_id _)

end BaseChangeComplexes

end

end MathlibExt.AlgebraicGeometry.FourierMukai.Internal
