/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.DegreeZero
public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.HenselObjects
import Mathlib.Algebra.Category.Ring.FinitePresentation

/-!
# Continuity of pro-étale cohomology

The cohomology of a finite constant sheaf on the pro-étale site commutes with cofiltered limits of
affine objects, and every class of positive degree on an affine object dies on an affine étale
cover.
-/

set_option backward.isDefEq.respectTransparency.types false

@[expose] public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Abelian TensorProduct
open IsLocalRing

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

variable {X : Scheme.{u}}

-- The map on functions of a morphism.
noncomputable abbrev onFunctions {U V : X.ProEt} (f : U ⟶ V) : functions V ⟶ functions U :=
  ((toScheme X).map f).appTop

theorem onFunctions_comp {U V W : X.ProEt} (f : U ⟶ V) (g : V ⟶ W) :
    onFunctions (f ≫ g) = onFunctions g ≫ onFunctions f := by
  rw [onFunctions, Functor.map_comp, Scheme.Hom.comp_appTop]

theorem hom_ext_of_isAffine {U V : X.ProEt} (hV : IsAffine V.left) {f g : U ⟶ V}
    (h : onFunctions f = onFunctions g) : f = g := by
  have : IsAffine ((toScheme X).obj V) := hV
  exact (toScheme X).map_injective (ext_of_isAffine h)

theorem appTop_eq_of_comp_toSpecΓ {W T : Scheme.{u}} (g : W ⟶ T) (φ : Γ(T, ⊤) ⟶ Γ(W, ⊤))
    (h : g ≫ T.toSpecΓ = W.toSpecΓ ≫ Spec.map φ) : g.appTop = φ := by
  have h2 := congrArg Scheme.Hom.appTop h
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
    Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality] at h2
  exact (Iso.cancel_iso_hom_left _ _ _).1 h2

-- Morphisms over `V` to an affine object are given by ring maps.
theorem exists_hom_of_ringHom {T V W : X.ProEt} (hT : IsAffine T.left) (hV : IsAffine V.left)
    (t : T ⟶ V) (f : W ⟶ V) (φ : functions T ⟶ functions W)
    (h : onFunctions t ≫ φ = onFunctions f) :
    ∃ g : W ⟶ T, g ≫ t = f ∧ onFunctions g = φ := by
  have hT' : IsAffine ((toScheme X).obj T) := hT
  have hV' : IsAffine ((toScheme X).obj V) := hV
  let g₀ : (toScheme X).obj W ⟶ (toScheme X).obj T :=
    ((toScheme X).obj W).toSpecΓ ≫ Spec.map φ ≫ ((toScheme X).obj T).isoSpec.inv
  have hg₀ : g₀.appTop = φ := appTop_eq_of_comp_toSpecΓ _ _ (by
    rw [← Scheme.isoSpec_hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  have hgt : g₀ ≫ (toScheme X).map t = (toScheme X).map f := by
    apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop, hg₀]
    exact h
  let g : W ⟶ T := MorphismProperty.Over.homMk g₀ (by
    have h1 : (toScheme X).map t ≫ V.hom = T.hom := Over.w ((ProEt.forget X).map t)
    have h2 : (toScheme X).map f ≫ V.hom = W.hom := Over.w ((ProEt.forget X).map f)
    change g₀ ≫ T.hom = W.hom
    rw [← h1, ← h2, ← hgt]
    rfl) trivial
  refine ⟨g, ?_, hg₀⟩
  apply (toScheme X).map_injective
  rw [Functor.map_comp]
  exact hgt

section Henselian

-- A weakly étale morphism from an affine scheme to the spectrum of a strictly henselian local ring
-- that hits the closed point has a section.
theorem exists_section_of_henselian {B : Type u} [CommRing B] [HenselianLocalRing B]
    [IsSepClosed (ResidueField B)] {T : Scheme.{u}} [IsAffine T] (t : T ⟶ Spec (.of B))
    [WeaklyEtale t] (τ : T) (hτ : t τ = closedPoint B) : ∃ s : Spec (.of B) ⟶ T, s ≫ t = 𝟙 _ := by
  let ψ : CommRingCat.of B ⟶ Γ(T, ⊤) := Spec.preimage (T.isoSpec.inv ≫ t)
  have hψ : Spec.map ψ = T.isoSpec.inv ≫ t := Spec.map_preimage _
  let _ : Algebra B Γ(T, ⊤) := ψ.hom.toAlgebra
  have hw : Algebra.WeaklyEtale B Γ(T, ⊤) := by
    rw [← weaklyEtale_SpecMap_iff]
    change WeaklyEtale (Spec.map ψ)
    rw [hψ, MorphismProperty.cancel_left_of_respectsIso @WeaklyEtale]
    infer_instance
  let P : PrimeSpectrum Γ(T, ⊤) := T.isoSpec.hom τ
  have hP : Spec.map ψ P = closedPoint B := by
    rw [hψ, ← hτ, ← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]
  obtain ⟨r⟩ := exists_retraction_of_henselian (A := B) P.asIdeal
    (congrArg PrimeSpectrum.asIdeal hP)
  refine ⟨Spec.map (CommRingCat.ofHom r.toRingHom) ≫ T.isoSpec.inv, ?_⟩
  rw [Category.assoc, ← hψ, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  exact r.commutes x

-- Positive degree cohomology of the spectrum of a strictly henselian local ring vanishes.
theorem eq_zero_of_henselian (F : Sheaf (ProEt.topology X) Ab.{u + 1}) {V : X.ProEt} {B : Type u}
    [CommRing B] [HenselianLocalRing B] [IsSepClosed (ResidueField B)]
    (e : (toScheme X).obj V ≅ Spec (.of B)) {n : ℕ}
    (y : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology X)).obj V) F (n + 1)) : y = 0 := by
  have hV : IsAffine ((toScheme X).obj V) := .of_isIso e.hom
  obtain ⟨T, t, hT, -, ht, hty⟩ := exists_cover_res_eq_zero n F hV y
  have hT' : IsAffine ((toScheme X).obj T) := hT
  obtain ⟨τ, hτ⟩ := ht (e.inv (closedPoint B))
  have hw : WeaklyEtale ((toScheme X).map t ≫ e.hom) :=
    MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  obtain ⟨s, hs⟩ := exists_section_of_henselian ((toScheme X).map t ≫ e.hom) τ (by
    rw [Scheme.Hom.comp_apply, hτ, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl)
  have hs' : (e.hom ≫ s) ≫ (toScheme X).map t = 𝟙 _ := by
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, hs, Category.comp_id, Category.id_comp]
  let s' : V ⟶ T := MorphismProperty.Over.homMk (e.hom ≫ s) (by
    have h1 : (toScheme X).map t ≫ V.hom = T.hom := Over.w ((ProEt.forget X).map t)
    change (e.hom ≫ s) ≫ T.hom = V.hom
    rw [← h1, ← Category.assoc]
    exact (congrArg (· ≫ V.hom) hs').trans (Category.id_comp _)) trivial
  have hs'' : s' ≫ t = 𝟙 V := by
    apply (toScheme X).map_injective
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    exact hs'
  rw [← res_id.{u + 1} (ProEt.topology X) F y, ← hs'', res_comp, hty]
  exact map_zero _

end Henselian

section EtaleCover

variable (U : X.ProEt) (hU : IsAffine U.left)

-- The algebraic closure of the residue field at a point.
abbrev closureAt (v : (toScheme X).obj U) : Type u :=
  AlgebraicClosure (((toScheme X).obj U).residueField v)

-- Evaluation of functions at a point.
noncomputable def evalAt (v : (toScheme X).obj U) : functions U →+* closureAt U v :=
  (algebraMap _ (closureAt U v)).comp (((toScheme X).obj U).evaluation ⊤ v trivial).hom

theorem evalAt_eq_zero_iff (v : (toScheme X).obj U) (r : functions U) :
    evalAt U v r = 0 ↔ v ∉ ((toScheme X).obj U).basicOpen r := by
  rw [evalAt, RingHom.comp_apply, map_eq_zero, ← not_iff_not, not_not]
  exact ((toScheme X).obj U).evaluation_ne_zero_iff_mem_basicOpen v trivial r

-- If the prime of a ring over the functions of `U` lies over the prime of `v`, its image is `v`.
theorem specTo_apply_eq {B : CommRingCat.{u}} (φ : functions U ⟶ B) (Q : PrimeSpectrum B)
    (v : (toScheme X).obj U) (h : ∀ r, φ.hom r ∈ Q.asIdeal ↔ evalAt U v r = 0) :
    specTo U hU φ Q = v := by
  have : IsAffine ((toScheme X).obj U) := hU
  have h1 : Spec.map φ Q = ((toScheme X).obj U).isoSpec.hom v := by
    refine PrimeSpectrum.ext (Ideal.ext fun r ↦ ?_)
    refine (h r).trans ((evalAt_eq_zero_iff U v r).trans ?_)
    have h2 := congrArg (fun O : ((toScheme X).obj U).Opens ↦ v ∈ O)
      (((toScheme X).obj U).toSpecΓ_preimage_basicOpen r)
    rw [Scheme.isoSpec_hom]
    refine (not_congr (iff_of_eq h2.symm)).trans ?_
    exact not_not
  rw [specTo, Scheme.Hom.comp_apply, h1, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
  rfl

-- Classes of `F` of degree `q` on affine objects that die in a cofiltered limit die at a finite
-- stage.
def AffineInj (F : Sheaf (ProEt.topology X) Ab.{u + 1}) (q : ℕ) : Prop :=
  ∀ ⦃I : Type u⦄ [SmallCategory I] [IsCofiltered I] (D : I ⥤ X.ProEt) (c : Cone D),
    (∀ i, IsAffine (D.obj i).left) → Nonempty (IsLimit c) →
      InjAt F q ((freeSheaf.{u + 1} (ProEt.topology X)).mapCone c)

-- The cohomology of `F` in degree `q` commutes with cofiltered limits of affine objects.
def AffineContinuous (F : Sheaf (ProEt.topology X) Ab.{u + 1}) (q : ℕ) : Prop :=
  ∀ ⦃I : Type u⦄ [SmallCategory I] [IsCofiltered I] (D : I ⥤ X.ProEt) (c : Cone D),
    (∀ i, IsAffine (D.obj i).left) → Nonempty (IsLimit c) →
      ContinuousAt.{u + 1} (ProEt.topology X) F q c

variable {F : Sheaf (ProEt.topology X) Ab.{u + 1}}

include hU in
-- A class that dies on the henselian local ring of a point dies on an étale neighbourhood.
theorem exists_nbhd_of_henselObj {q : ℕ} (hF : AffineInj F q) (Ω : Type u) [Field Ω]
    [Algebra (functions U) Ω]
    (y : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology X)).obj U) F q)
    (hy : res.{u + 1} _ F (henselι U hU Ω) y = 0) :
    ∃ E : EtaleNbhd (functions U) Ω, res.{u + 1} _ F (specι U hU E.ring inferInstance) y = 0 := by
  obtain ⟨E₀⟩ := (inferInstance : IsFiltered (EtaleNbhd (functions U) Ω)).nonempty
  obtain ⟨E, f, hf⟩ := hF (nbhdDiagram U hU Ω) (nbhdCone U hU Ω)
    (fun E ↦ isAffine_specObj U hU E.unop.ring inferInstance) (nonempty_isLimit_nbhdCone U hU Ω)
      (op E₀)
    (res.{u + 1} _ F (specι U hU E₀.ring inferInstance) y) (by
      change res.{u + 1} _ F (henselπ U hU Ω E₀) _ = 0
      rw [← res_comp, henselπ_ι]
      exact hy)
  refine ⟨E.unop, ?_⟩
  have hf' : res.{u + 1} _ F (specMap U hU inferInstance inferInstance f.unop.1)
    (res.{u + 1} _ F (specι U hU E₀.ring inferInstance) y) = 0 := hf
  rwa [← res_comp, specMap_ι] at hf'

include hU in
-- **Étale local triviality.** Under injectivity in the limit, a class of positive degree on an
-- affine object dies on an affine object étale over it and covering it.
theorem exists_etale_cover_res_eq_zero {q : ℕ} (hF : AffineInj F (q + 1))
    (y : Ext.{u + 1} ((freeSheaf.{u + 1} (ProEt.topology X)).obj U) F (q + 1)) :
    ∃ (T : X.ProEt) (t : T ⟶ U), IsAffine T.left ∧ Etale ((toScheme X).map t) ∧
      Function.Surjective ((toScheme X).map t) ∧ res.{u + 1} _ F t y = 0 := by
  have hU' : IsAffine ((toScheme X).obj U) := hU
  let _ : ∀ v : (toScheme X).obj U, Algebra (functions U) (closureAt U v) := fun v ↦
    (evalAt U v).toAlgebra
  have key : ∀ v : (toScheme X).obj U, ∃ E : EtaleNbhd (functions U) (closureAt U v),
      res.{u + 1} _ F (specι U hU E.ring inferInstance) y = 0 := by
    intro v
    refine exists_nbhd_of_henselObj U hU hF (closureAt U v) y ?_
    have h1 := henselianLocalRing_henselRing U (closureAt U v)
    have h2 : IsSepClosed (ResidueField (henselRing U (closureAt U v))) :=
      EtaleNbhd.isSepClosed_residueField (colimit.isColimit _)
    exact eq_zero_of_henselian F (henselObjIso U hU (closureAt U v)) _
  choose E hE using key
  have hmem : ∀ v, ∃ w, (toScheme X).map (specι U hU (E v).ring inferInstance) w = v := by
    intro v
    refine ⟨⟨RingHom.ker (E v).point, RingHom.ker_isPrime _⟩, ?_⟩
    refine specTo_apply_eq U hU _ _ v fun r ↦ ?_
    change (E v).point (algebraMap _ _ r) = 0 ↔ _
    rw [(E v).point.commutes]
    rfl
  have het : ∀ v, Etale ((toScheme X).map (specι U hU (E v).ring inferInstance)) := fun v ↦
    etale_specTo U hU (E v).ring
  have hopen : ∀ v, IsOpen (Set.range ((toScheme X).map (specι U hU (E v).ring inferInstance))) :=
    fun v ↦ by
      have := het v
      exact ((toScheme X).map (specι U hU (E v).ring inferInstance)).isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := (isCompact_univ (X := (toScheme X).obj U)).elim_finite_subcover _ hopen
    fun v _ ↦ Set.mem_iUnion.2 ⟨v, hmem v⟩
  let T : t → X.ProEt := fun v ↦ specObj U hU (E v).ring inferInstance
  have hT : ∀ v, IsAffine (T v).left := fun v ↦ isAffine_specObj U hU _ _
  refine ⟨sigmaObj T, sigmaDesc T fun v ↦ specι U hU (E v).ring inferInstance,
    isAffine_sigmaObj T hT, IsZariskiLocalAtSource.sigmaDesc fun v ↦ het v, fun v ↦ ?_,
    eq_zero_of_res_sigmaι T hT F _ fun v ↦ ?_⟩
  · obtain ⟨w, hw, a, ha⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ v))
    refine ⟨(toScheme X).map (sigmaι T ⟨w, hw⟩) a, ?_⟩
    rw [← ha, ← Scheme.Hom.comp_apply, ← Functor.map_comp, sigmaι_desc]
  · rw [← res_comp, sigmaι_desc]
    exact hE v

end EtaleCover

section Descent

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ X.ProEt)
  (hD : ∀ i, IsAffine (D.obj i).left) (c : Cone D) (hc : IsLimit c)

include hD hc in
-- The functions on a cofiltered limit of affine objects are the filtered colimit.
theorem nonempty_isColimit_functions :
    Nonempty (IsColimit (Scheme.Γ.mapCocone ((toScheme X).mapCone c).op)) := by
  have hA : ∀ i, IsAffine ((D ⋙ toScheme X).obj i) := hD
  obtain ⟨hc'⟩ := nonempty_isLimit_mapCone D hD hc
  exact nonempty_isColimit_Γ_mapCocone (D ⋙ toScheme X) _ hc'

-- The universal property of the tensor product, for ring maps.
theorem exists_tensor_desc {R A B P : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing P]
    [Algebra R A] [Algebra R B] (a : A →+* P) (b : B →+* P)
    (h : ∀ r, a (algebraMap R A r) = b (algebraMap R B r)) :
    ∃ f : A ⊗[R] B →+* P, (∀ x, f (x ⊗ₜ 1) = a x) ∧ ∀ y, f (1 ⊗ₜ y) = b y := by
  let _ : Algebra R P := (a.comp (algebraMap R A)).toAlgebra
  let a' : A →ₐ[R] P := { a with commutes' := fun r ↦ rfl }
  let b' : B →ₐ[R] P := { b with commutes' := fun r ↦ (h r).symm }
  refine ⟨(Algebra.TensorProduct.lift a' b' fun _ _ ↦ Commute.all _ _).toRingHom, fun x ↦ ?_,
    fun y ↦ ?_⟩
  · change Algebra.TensorProduct.lift a' b' _ (x ⊗ₜ 1) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  · change Algebra.TensorProduct.lift a' b' _ (1 ⊗ₜ y) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl

theorem ringHom_ext_ulift {P : Type*} [CommRing P] (a b : ULift.{u} ℤ →+* P) : a = b := by
  have h : a.comp (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).symm.toRingHom =
      b.comp (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).symm.toRingHom := RingHom.ext_int _ _
  exact RingHom.ext fun x ↦ RingHom.congr_fun h x.down

-- An étale algebra over a filtered colimit of rings comes from an étale algebra at a finite stage.
theorem exists_etale_stage {J : Type u} [Category.{u} J] [IsFiltered J] {G : J ⥤ CommRingCat.{u}}
    {d : Cocone G} (hd : IsColimit d) (B : Type u) [CommRing B] [Algebra d.pt B]
    [Algebra.Etale d.pt B] : ∃ (j : J) (B' : Type u) (_ : CommRing B') (_ : Algebra (G.obj j) B')
      (_ : Algebra.Etale (G.obj j) B') (φ : B' →+* B),
        φ.comp (algebraMap (G.obj j) B') = (algebraMap d.pt B).comp (d.ι.app j).hom ∧
        ∀ (P : Type u) [CommRing P] (a : d.pt →+* P) (b : B' →+* P),
          a.comp (d.ι.app j).hom = b.comp (algebraMap (G.obj j) B') →
            ∃ f : B →+* P, f.comp (algebraMap d.pt B) = a := by
  let R := ULift.{u} ℤ
  let _ : Algebra R d.pt :=
    ((algebraMap ℤ d.pt).comp (ULift.ringEquiv : R ≃+* ℤ).toRingHom).toAlgebra
  have hR : IsNoetherianRing R :=
    isNoetherianRing_of_ringEquiv ℤ (ULift.ringEquiv : R ≃+* ℤ).symm
  obtain ⟨A₀, B₀, _, _, hfg, _, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg R d.pt B
  have hfp : (algebraMap R A₀).FinitePresentation := by
    rw [← RingHom.FinitePresentation.of_finiteType, RingHom.finiteType_algebraMap]
    exact A₀.fg_iff_finiteType.1 hfg
  let α : (Functor.const J).obj (CommRingCat.of R) ⟶ G :=
    { app := fun j ↦ CommRingCat.ofHom
        ((algebraMap ℤ (G.obj j)).comp (ULift.ringEquiv : R ≃+* ℤ).toRingHom)
      naturality := fun _ _ _ ↦ CommRingCat.hom_ext (ringHom_ext_ulift _ _) }
  obtain ⟨j, g, -, hg⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
    (CommRingCat.of R) G α (CommRingCat.ofHom (algebraMap R A₀)) d hd hfp
    (CommRingCat.ofHom A₀.val.toRingHom) fun i ↦ CommRingCat.hom_ext (ringHom_ext_ulift _ _)
  have hg' : ∀ r : A₀, (d.ι.app j).hom (g.hom r) = (r : d.pt) := fun r ↦
    (congrArg (fun t : CommRingCat.of A₀ ⟶ d.pt ↦ t.hom r) hg).symm
  let _ : Algebra A₀ (G.obj j) := g.hom.toAlgebra
  have he : ∀ r : A₀, e.symm (1 ⊗ₜ algebraMap A₀ B₀ r) = algebraMap d.pt B r := fun r ↦ by
    rw [← e.symm.commutes, Algebra.TensorProduct.algebraMap_apply]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
    exact congrArg (· ⊗ₜ[A₀] (1 : B₀)) (Algebra.algebraMap_eq_smul_one (A := d.pt) r).symm
  obtain ⟨φ, hφ₁, -⟩ := exists_tensor_desc (R := A₀) (A := G.obj j) (B := B₀)
    ((algebraMap d.pt B).comp (d.ι.app j).hom)
    (e.symm.toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeRight : B₀ →ₐ[A₀] d.pt ⊗[A₀] B₀).toRingHom) (fun r ↦ by
      refine (congrArg (algebraMap d.pt B) (hg' r)).trans (he r).symm)
  refine ⟨j, G.obj j ⊗[A₀] B₀, inferInstance, inferInstance, inferInstance, φ,
    RingHom.ext hφ₁, fun P _ a b hab ↦ ?_⟩
  obtain ⟨f, hf₁, -⟩ := exists_tensor_desc (R := A₀) (A := d.pt) (B := B₀) a
    (b.comp (Algebra.TensorProduct.includeRight : B₀ →ₐ[A₀] G.obj j ⊗[A₀] B₀).toRingHom)
    (fun r ↦ by
      refine (congrArg a (hg' r)).symm.trans ((RingHom.congr_fun hab (g.hom r)).trans ?_)
      refine congrArg b ?_
      change (algebraMap A₀ (G.obj j) r) ⊗ₜ[A₀] (1 : B₀) = 1 ⊗ₜ algebraMap A₀ B₀ r
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul])
  refine ⟨f.comp e.toRingEquiv.toRingHom, RingHom.ext fun x ↦ ?_⟩
  change f (e (algebraMap d.pt B x)) = a x
  rw [e.commutes, Algebra.TensorProduct.algebraMap_apply]
  exact hf₁ x

omit [IsCofiltered I] in
-- The map on functions of the structure morphism of `specObj`.
theorem onFunctions_specι (V : X.ProEt) (hV : IsAffine V.left) (B : Type u) [CommRing B]
    [Algebra (functions V) B] (hB : Algebra.WeaklyEtale (functions V) B) :
    onFunctions (specι V hV B hB) ≫ (Scheme.ΓSpecIso (.of B)).hom =
      CommRingCat.ofHom (algebraMap (functions V) B) := by
  have hV' : IsAffine ((toScheme X).obj V) := hV
  have h1 : ((toScheme X).obj V).isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso (functions V)).hom =
    𝟙 _ := by
    rw [← Scheme.toSpecΓ_appTop, ← Scheme.isoSpec_hom, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
    rfl
  change (Spec.map (CommRingCat.ofHom (algebraMap (functions V) B)) ≫
    ((toScheme X).obj V).isoSpec.inv).appTop ≫ _ = _
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality, ← Category.assoc]
  exact (congrArg (· ≫ CommRingCat.ofHom (algebraMap (functions V) B)) h1).trans
    (Category.id_comp _)

omit [IsCofiltered I] in
theorem exists_mem_pullback {U V W : X.ProEt} (f : U ⟶ W) (g : V ⟶ W) (u : (toScheme X).obj U)
    (v : (toScheme X).obj V) (h : (toScheme X).map f u = (toScheme X).map g v) :
    ∃ z : (toScheme X).obj (pullback f g), (toScheme X).map (pullback.fst f g) z = u ∧
      (toScheme X).map (pullback.snd f g) z = v := by
  have hP : IsPullback ((toScheme X).map (pullback.fst f g)) ((toScheme X).map (pullback.snd f g))
      ((toScheme X).map f) ((toScheme X).map g) := (IsPullback.of_hasPullback f g).map (toScheme X)
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback u v h
  refine ⟨hP.isoPullback.inv z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, hP.isoPullback_inv_fst, hz₁]
  · rw [← Scheme.Hom.comp_apply, hP.isoPullback_inv_snd, hz₂]

include hD hc in
-- **Descent of étale covers.** An affine étale cover of a cofiltered limit of affine objects is
-- refined by the base change of an affine cover of a finite stage.
theorem exists_cover_descent {T : X.ProEt} (t : T ⟶ c.pt) (hT : IsAffine T.left)
    (ht : Etale ((toScheme X).map t)) (hts : Function.Surjective ((toScheme X).map t)) :
    ∃ (j : I) (T' : X.ProEt) (t' : T' ⟶ D.obj j) (g : pullback t' (leg c j) ⟶ T),
      IsAffine T'.left ∧ IsCover t' ∧ g ≫ t = pullback.snd t' (leg c j) := by
  have hA : ∀ i, IsAffine ((D ⋙ toScheme X).obj i) := hD
  have hcA : IsAffine ((toScheme X).obj c.pt) := isAffine_of_isLimit_cofiltered D hD hc
  have hTA : IsAffine ((toScheme X).obj T) := hT
  obtain ⟨hd⟩ := nonempty_isColimit_functions D hD c hc
  have het : @Algebra.Etale (functions c.pt) (functions T) _ _ (onFunctions t).hom.toAlgebra :=
    (HasRingHomProperty.iff_of_isAffine (P := @Etale)).1 ht
  obtain ⟨⟨j⟩, B', _, _, _, φ, hφ, hdesc⟩ := @exists_etale_stage _ _ _ _ _ hd (functions T) _
    (onFunctions t).hom.toAlgebra het
  let _ : Algebra (functions (D.obj j)) B' :=
    inferInstanceAs (Algebra (((D ⋙ toScheme X).op ⋙ Scheme.Γ).obj (op j)) B')
  have : Algebra.Etale (functions (D.obj j)) B' :=
    inferInstanceAs (Algebra.Etale (((D ⋙ toScheme X).op ⋙ Scheme.Γ).obj (op j)) B')
  let T₁ := specObj (D.obj j) (hD j) B' inferInstance
  let t₁ : T₁ ⟶ D.obj j := specι (D.obj j) (hD j) B' inferInstance
  have hT₁ : IsAffine T₁.left := isAffine_specObj _ _ _ _
  let γ : functions T₁ ≅ .of B' := Scheme.ΓSpecIso (.of B')
  have hγ : onFunctions t₁ ≫ γ.hom = CommRingCat.ofHom (algebraMap (functions (D.obj j)) B') :=
    onFunctions_specι (D.obj j) (hD j) B' inferInstance
  -- `T` maps to `T₁`
  obtain ⟨h, hh, -⟩ := exists_hom_of_ringHom hT₁ (hD j) t₁ (t ≫ leg c j)
    (γ.hom ≫ CommRingCat.ofHom φ) (by
      rw [← Category.assoc, hγ, onFunctions_comp]
      exact CommRingCat.hom_ext hφ)
  -- the image of `T₁` contains the image of the limit, hence that of a later stage
  have ht₁ : Etale ((toScheme X).map t₁) := etale_specTo (D.obj j) (hD j) B'
  let O : ((D ⋙ toScheme X).obj j).Opens :=
    ⟨Set.range ((toScheme X).map t₁), ((toScheme X).map t₁).isOpenMap.isOpen_range⟩
  obtain ⟨hc'⟩ := nonempty_isLimit_mapCone D hD hc
  obtain ⟨k, f, hf⟩ := exists_map_eq_top (D ⋙ toScheme X) _ hc' O (top_le_iff.1 fun x _ ↦ by
    obtain ⟨τ, rfl⟩ := hts x
    refine ⟨(toScheme X).map h τ, ?_⟩
    have h1 := congrArg (fun a ↦ (toScheme X).map a τ) hh
    simp only [Functor.map_comp, Scheme.Hom.comp_apply] at h1
    exact h1)
  let t₂ : pullback t₁ (D.map f) ⟶ D.obj k := pullback.snd t₁ (D.map f)
  have hT₂ : IsAffine (pullback t₁ (D.map f)).left := isAffine_pullback _ _ hT₁ (hD k) (hD j)
  have ht₂ : Function.Surjective ((toScheme X).map t₂) := fun y ↦ by
    have h1 : y ∈ (D ⋙ toScheme X).map f ⁻¹ᵁ O := by rw [hf]; trivial
    obtain ⟨y', hy'⟩ := h1
    obtain ⟨z, -, hz⟩ := exists_mem_pullback t₁ (D.map f) y' y hy'
    exact ⟨z, hz⟩
  -- the base change to the limit maps to `T`
  let P := pullback t₂ (leg c k)
  let p₁ : P ⟶ T₁ := pullback.fst t₂ (leg c k) ≫ pullback.fst t₁ (D.map f)
  let p₂ : P ⟶ c.pt := pullback.snd t₂ (leg c k)
  have hp : p₁ ≫ t₁ = p₂ ≫ leg c j := by
    change (pullback.fst t₂ (leg c k) ≫ pullback.fst t₁ (D.map f)) ≫ t₁ = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (pullback.fst t₂ (leg c k) ≫ t₂) ≫ D.map f = _
    rw [pullback.condition, Category.assoc, leg_w]
  have hp' : onFunctions t₁ ≫ onFunctions p₁ = onFunctions (leg c j) ≫ onFunctions p₂ := by
    rw [← onFunctions_comp, ← onFunctions_comp, hp]
  obtain ⟨ψ, hψ⟩ := hdesc (functions P) (onFunctions p₂).hom (γ.inv ≫ onFunctions p₁).hom (by
    have h1 : CommRingCat.ofHom (algebraMap (functions (D.obj j)) B') ≫ γ.inv ≫ onFunctions p₁ =
        onFunctions (leg c j) ≫ onFunctions p₂ := by
      rw [← hγ, Category.assoc, Iso.hom_inv_id_assoc, hp']
    exact (congrArg CommRingCat.Hom.hom h1).symm)
  obtain ⟨g, hg, -⟩ := exists_hom_of_ringHom hT hcA t p₂ (CommRingCat.ofHom ψ)
    (CommRingCat.hom_ext hψ)
  exact ⟨k, _, t₂, g, hT₂, isCover_of_surjective _ (hD k) hT₂ ht₂, hg⟩

end Descent

section Main

variable {F : Sheaf (ProEt.topology X) Ab.{u + 1}}

-- Continuity for the Čech terms of a cover of a stage of a cofiltered system.
theorem continuousAt_cech {m : ℕ} (hF : AffineContinuous F m) {I : Type u} [Category.{u} I]
    [IsCofiltered I] (D : I ⥤ X.ProEt) (hD : ∀ i, IsAffine (D.obj i).left) (c : Cone D)
    (hc : IsLimit c) {i : I} {T : X.ProEt} (t : T ⟶ D.obj i) (hT : IsAffine T.left) (n : ℕ) :
    ContinuousAt.{u + 1} (ProEt.topology X) F m ((cechEval n).mapCone (coverCone t c)) :=
  hF (coverSystem t ⋙ cechEval n) _
    (fun j ↦ isAffine_widePullback (ι := Fin (n + 1)) (pullback.snd t (D.map j.hom))
      (isAffine_pullback _ _ hT (hD _) (hD _)) (hD _))
    ⟨isLimitCechEval n (coverCone t c) (isLimitCoverLeft t hc) (isLimitCoverRight t hc)⟩

theorem affineInj_of_lt {q : ℕ} (h : ∀ m < q + 1, AffineContinuous F m) :
    AffineInj F (q + 1) := by
  intro I _ _ D c hD ⟨hc⟩ i y hy
  obtain ⟨T, t, hT, ht, -, hty⟩ := exists_cover_res_eq_zero q F (hD i) y
  exact exists_res_eq_zero.{u + 1} c _ F t ht (q + 1)
    (fun m hm n ↦ continuousAt_cech (h m hm) D hD c hc t hT n) y hty hy

theorem affineContinuous_succ {q : ℕ} (h : ∀ m < q + 1, AffineContinuous F m) :
    AffineContinuous F (q + 1) := by
  intro I _ _ D c hD ⟨hc⟩
  have hinj := affineInj_of_lt h
  refine ⟨hinj D c hD ⟨hc⟩, fun y ↦ ?_⟩
  obtain ⟨T, t, hT, het, hts, hty⟩ := exists_etale_cover_res_eq_zero c.pt
    (isAffine_of_isLimit_cofiltered D hD hc) hinj y
  obtain ⟨j, T', t', g, hT', ht', hg⟩ := exists_cover_descent D hD c hc t hT het hts
  refine exists_res_eq.{u + 1} c _ F t' ht' (q + 1)
    (fun m hm n ↦ continuousAt_cech (h m hm) D hD c hc t' hT' n) y ?_
  rw [← hg, res_comp, hty]
  exact map_zero _

-- **Continuity.** The cohomology of a finite constant sheaf on the pro-étale site commutes with
-- cofiltered limits of affine objects.
theorem affineContinuous (A : Type) [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [AddCommGroup A] [IsTopologicalAddGroup A] (q : ℕ) :
    AffineContinuous (contSheaf X A) q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    match q with
    | 0 => exact fun I _ _ D c hD ⟨hc⟩ ↦ continuousAt_zero D hD c hc
    | q + 1 => exact affineContinuous_succ ih

end Main

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
