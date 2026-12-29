/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Modules.CechCoefficients
public import MathlibExt.AlgebraicGeometry.SphericalTwists.PullbackSections

import Mathlib.Tactic

/-!
# Sections of base changes and of pullbacks over affine open subsets

Let `f : X ⟶ S` be a morphism of schemes and `V` an affine open subset of `S`. This file gives two
kinds of sheaves of modules `F` on `X` whose sections over the affine open subsets `W` of `f⁻¹(V)`
are obtained from those of `𝒪_X` by extension of coefficients, that is, for which the map
`AlgebraicGeometry.Scheme.Modules.coefficientMap` is bijective:

* the pullback of a quasi-coherent sheaf of modules `J` on `S`, with coefficients `Γ(J, V)`;
* the direct image of the structure sheaf of the base change of `X` along a morphism
  `Spec K ⟶ V`, with coefficients `K`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.constantSections`: the elements of `K` as sections of the
  direct image of the structure sheaf of the base change.
* `AlgebraicGeometry.Scheme.Modules.pullbackSections`: the pullbacks of the sections of `J`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.bijective_coefficientMap_constantSections`
* `AlgebraicGeometry.Scheme.Modules.bijective_coefficientMap_pullbackSections`
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries (structureModule)

universe u

namespace AlgebraicGeometry.Scheme.Modules

open SectionsOver (ofSection toFunction)

/-- Let `A`, `B`, `C` and `D` be the corners of a pushout square of commutative rings, `M` and `N`
modules over `A` identified with `C` and `B`, and `Q` a module over `A` identified with `D` as an
additive group. An `A`-linear map `M ⊗ N → Q` that corresponds to the product `C × B → D` is
bijective. -/
private theorem bijective_of_isPushout {A B C D : CommRingCat.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {i : B ⟶ D} {j : C ⟶ D} (h : IsPushout f g i j) {M N Q : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [AddCommGroup Q] [Module A Q] (m : M ≃+ C)
    (hm : ∀ (a : A) x, m (a • x) = g a * m x) (n : N ≃+ B) (hn : ∀ (a : A) x, n (a • x) = f a * n x)
    (d : Q ≃+ D) (φ : M ⊗[A] N →ₗ[A] Q)
    (hφ : ∀ x y, d (φ (x ⊗ₜ y)) = i (n y) * j (m x)) : Function.Bijective φ := by
  let _ := f.hom.toAlgebra
  let _ := g.hom.toAlgebra
  let _ := i.hom.toAlgebra
  let _ := j.hom.toAlgebra
  let _ := (g ≫ j).hom.toAlgebra
  have h1 : IsScalarTower A C D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have h2 : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq fun a ↦
    (congr($(h.w) a)).symm
  have h3 : Algebra.IsPushout A C B D := by
    rw [← CommRingCat.isPushout_iff_isPushout]
    exact h.flip
  let m' : M ≃ₗ[A] C := { m with map_smul' := hm }
  let n' : N ≃ₗ[A] B := { n with map_smul' := hn }
  let e : M ⊗[A] N → D := (Algebra.IsPushout.equiv A C B D) ∘ (TensorProduct.congr m' n')
  have he : d ∘ φ = e := by
    funext x
    induction x with
    | add x y hx hy =>
      have h4 : ∀ x y, e (x + y) = e x + e y := fun x y ↦ by
        simp only [e, Function.comp_apply, map_add]
      rw [h4, ← hx, ← hy, Function.comp_apply, map_add, map_add]
      rfl
    | tmul x y =>
      simp only [Function.comp_apply, hφ, e, TensorProduct.congr_tmul,
        Algebra.IsPushout.equiv_tmul]
      rw [mul_comm]
      rfl
  refine (Function.Bijective.of_comp_iff' d.bijective φ).mp ?_
  rw [he]
  exact (AlgEquiv.bijective _).comp (LinearEquiv.bijective _)

variable {X S : Scheme.{u}} {f : X ⟶ S} {V : S.Opens}

section Fibre

variable {X' : Scheme.{u}} (g : X' ⟶ X)

/-- For a morphism `g : X' ⟶ X` and an open subset `W` of `X`, the identification of the functions
on `g⁻¹(W)` with the sections over `W` of the direct image of the structure sheaf of `X'`. -/
noncomputable def directImageSection (W : X.Opens) :
    Γ(X', g ⁻¹ᵁ W) ≃+ Γ((pushforward g).obj (structureModule X'), W) := AddEquiv.refl _

/-- For a morphism `g : X' ⟶ X`, a function on an open subset `W` of `X` acts on the sections over
`W` of the direct image of the structure sheaf of `X'`, regarded as functions on `g⁻¹(W)`, as the
product with its pullback along `g`. -/
theorem smul_directImageSection (W : X.Opens) (c : Γ(X, W)) (x : Γ(X', g ⁻¹ᵁ W)) :
    c • directImageSection g W x = directImageSection g W (g.app W c * x) := rfl

/-- For a morphism `g : X' ⟶ X` and open subsets `W' ≤ W` of `X`, the restriction to `W'` of a
section over `W` of the direct image of the structure sheaf of `X'`, regarded as a function on
`g⁻¹(W)`, is the restriction of this function to `g⁻¹(W')`. -/
theorem restr_directImageSection {W W' : X.Opens} (h : W' ≤ W) (x : Γ(X', g ⁻¹ᵁ W)) :
    restr _ h (directImageSection g W x) =
      directImageSection g W' (X'.presheaf.map (homOfLE (g.preimage_mono h)).op x) := rfl

variable {g} {K : Type u} [CommRing K] [Algebra Γ(S, V) K]
  {q : X' ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ S} (H : IsPullback g q f p) (hp : ⊤ ≤ p ⁻¹ᵁ V)
  (hK : ∀ r, algebraMap Γ(S, V) K r = (ΓSpecIso (.of K)).hom (p.appLE V ⊤ hp r))

omit [Algebra Γ(S, V) K] in
include H in
private theorem appLE_appLE_eq (r : Γ(S, V)) :
    q.appLE ⊤ (g ⁻¹ᵁ f ⁻¹ᵁ V) (le_top.trans_eq q.preimage_top.symm) (p.appLE V ⊤ hp r) =
      g.app (f ⁻¹ᵁ V) (f.appLE V (f ⁻¹ᵁ V) le_rfl r) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE,
    ← Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_comp_appLE]
  simp only [H.w]

/-- For a cartesian square with base `Spec K ⟶ S` factoring through the open subset `V`, where `K`
is an algebra over the functions on `V` through this morphism, the constant functions on the base
change `X'` of `X`, as sections over `f⁻¹(V)` of the direct image of the structure sheaf of `X'`. -/
noncomputable def constantSections : K →ₗ[Γ(S, V)]
    SectionsOver f V ((pushforward g).obj (structureModule X')) (le_refl (f ⁻¹ᵁ V)) where
  toFun k := ofSection _ (directImageSection g _
    (q.appLE ⊤ (g ⁻¹ᵁ f ⁻¹ᵁ V) (le_top.trans_eq q.preimage_top.symm) ((ΓSpecIso (.of K)).inv k)))
  map_add' k k' := by
    rw [map_add, map_add, map_add, map_add]
  map_smul' r k := by
    rw [RingHom.id_apply, SectionsOver.smul_ofSection, Algebra.smul_def, map_mul, map_mul, hK,
      smul_directImageSection]
    congr 3
    rw [← appLE_appLE_eq H hp r]
    simp

/-- For a cartesian square with base `Spec K ⟶ S` factoring through the open subset `V`, the map
`constantSections` sends an element `k` of `K` to the pullback of `k`, regarded as a function on
`Spec K`, to the base change of `X`. -/
theorem constantSections_apply (k : K) : constantSections H hp hK k =
    ofSection _ (directImageSection g _ (q.appLE ⊤ (g ⁻¹ᵁ f ⁻¹ᵁ V)
      (le_top.trans_eq q.preimage_top.symm) ((ΓSpecIso (.of K)).inv k))) := rfl

/-- For a cartesian square with base `Spec K ⟶ S` factoring through the affine open subset `V`,
where `K` is an algebra over the functions on `V` through this morphism, the sections over an affine
open subset `W ≤ f⁻¹(V)` of the direct image of the structure sheaf of the base change of `X` are
`K ⊗ Γ(X, W)`, through `constantSections`. -/
theorem bijective_coefficientMap_constantSections (hV : IsAffineOpen V) {W : X.Opens}
    (hW : W ≤ f ⁻¹ᵁ V) (hW' : IsAffineOpen W) :
    Function.Bijective (coefficientMap (constantSections H hp hK) hW) := by
  have h := (isIso_pushoutSection_iff H hp hW (UY := g ⁻¹ᵁ W) (by simp)).mp
    (isIso_pushoutSection_of_isAffineOpen H hp hW (by simp) hV (isAffineOpen_top _) hW')
  refine bijective_of_isPushout h
    (m := (ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.toAddEquiv) (fun a x ↦ ?_)
    (n := toFunction hW) (fun a x ↦ SectionsOver.toFunction_smul hW a x)
    (d := (ofSection hW).symm.trans (directImageSection g W).symm) _ fun x y ↦ ?_
  · change (ΓSpecIso (.of K)).inv (a • x) = p.appLE V ⊤ hp a * (ΓSpecIso (.of K)).inv x
    rw [Algebra.smul_def, map_mul, hK]
    simp
  · rw [coefficientMap_tmul, coefficientRestr, LinearMap.comp_apply, constantSections_apply,
      SectionsOver.restrict_ofSection, AddEquiv.symm_apply_apply, restr_directImageSection,
      smul_directImageSection, AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
      AddEquiv.symm_apply_apply, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map,
      Scheme.Hom.appLE_eq_app]
    rfl

end Fibre

section Pullback

open MathlibExt.AlgebraicGeometry.PullbackSections
open MathlibExt.AlgebraicGeometry.AffineVanishing (qc qc_iff)

variable (f) (J : S.Modules)

/-- Let `jU : Spec A ⟶ S` and `jW : Spec C ⟶ X` be open immersions with images `U` and `W`,
compatible with `f` and a ring homomorphism `g : A ⟶ C`. If the restriction of `J` to `Spec A` is
quasi-coherent, then the sections over `W` of the pullback of `J` are `C ⊗ Γ(J, U)`, and `c` times
the pullback of `m` corresponds to `c ⊗ m`. -/
private theorem exists_equiv_aux {A C : CommRingCat.{u}} (g : A ⟶ C) (jU : Spec A ⟶ S)
    [IsOpenImmersion jU] (jW : Spec C ⟶ X) [IsOpenImmersion jW] (comm : Spec.map g ≫ jU = jW ≫ f)
    (hJ : qc A ((restrictFunctor jU).obj J)) {U : S.Opens} {W : X.Opens} (hU : jU ''ᵁ ⊤ = U)
    (hW : jW ''ᵁ ⊤ = W) (h : W ≤ f ⁻¹ᵁ U) :
    letI := g.hom.toAlgebra
    ∃ (M : ModuleCat.{u} A) (e : Γ(J, U) ≃+ M) (δ : Γ((pullback f).obj J, W) ≃+ C ⊗[A] M),
      (∀ (a : A) (r : Γ(S, U)), r = S.presheaf.map (eqToHom hU.symm).op
        ((jU.appIso ⊤).inv ((ΓSpecIso A).inv a)) → ∀ m, e (r • m) = a • e m) ∧
      ∀ (c : C) (r : Γ(X, W)), r = X.presheaf.map (eqToHom hW.symm).op
        ((jW.appIso ⊤).inv ((ΓSpecIso C).inv c)) → ∀ m, δ (r • pull f h J m) = c ⊗ₜ e m := by
  subst hU hW
  obtain ⟨M, e, e', he⟩ := exists_top g _ hJ
  let κ := (restrictPullbackIso f g jU jW comm).hom.app J
  have hκ : Function.Bijective (κ.app ⊤) := ConcreteCategory.bijective_of_isIso (κ.app ⊤)
  refine ⟨M, e.toAddEquiv, (AddEquiv.ofBijective (κ.app ⊤).hom hκ).trans e'.toAddEquiv,
    fun a r hr m ↦ ?_, fun c r hr m ↦ ?_⟩
  · have h2 : r = (jU.appIso ⊤).inv ((ΓSpecIso A).inv a) := by
      rw [hr]
      exact congr($(S.presheaf.map_id _) _)
    refine Eq.trans ?_ (e.map_smul a m)
    rw [h2]
    refine congrArg e ?_
    refine Eq.trans ?_ (smul_Spec_def (M := (restrictFunctor jU).obj J) (U := ⊤) a m).symm
    refine congrArg (fun a : Γ(Spec A, ⊤) => a • (show Γ((restrictFunctor jU).obj J, ⊤) from m)) ?_
    exact (congr($((Spec A).presheaf.map_id _) _)).symm
  · let P := pullTop g ((restrictFunctor jU).obj J) m
    have h2 : r = (jW.appIso ⊤).inv ((ΓSpecIso C).inv c) := by
      rw [hr]
      exact congr($(X.presheaf.map_id _) _)
    have h3 : κ.app ⊤ (r • pull f h J m) = c • P := by
      refine (congrArg (fun a : Γ(X, jW ''ᵁ ⊤) => κ.app ⊤ (a • pull f h J m)) h2).trans ?_
      refine (Hom.app_smul κ (U := ⊤) ((ΓSpecIso C).inv c) (pull f h J m)).trans ?_
      refine (congrArg (fun y => ((ΓSpecIso C).inv c) • y)
        (restrictPullbackIso_pull f g jU jW comm J h m)).trans ?_
      refine (congrArg (fun a : Γ(Spec C, ⊤) => a • P) ?_).trans (smul_Spec_def c _).symm
      exact (congr($((Spec C).presheaf.map_id _) _)).symm
    refine (congrArg e' h3).trans ((e'.map_smul c P).trans ?_)
    refine (congrArg (fun y ↦ c • y) (he m)).trans ?_
    refine (ModuleCat.ExtendScalars.smul_tmul g.hom c (1 : C) (e m)).trans ?_
    rw [mul_one]
    rfl

variable {J}

/-- The pullbacks of the sections of `J` over `V`, as a linear map to the sections of the pullback
of `J` over `f⁻¹(V)`. -/
noncomputable def pullbackSections (V : S.Opens) (J : S.Modules) :
    Γ(J, V) →ₗ[Γ(S, V)] SectionsOver f V ((pullback f).obj J) (le_refl (f ⁻¹ᵁ V)) where
  toFun m := ofSection _ (pull f le_rfl J m)
  map_add' m m' := by rw [map_add, map_add]
  map_smul' r m := by rw [pull_smul, RingHom.id_apply, SectionsOver.smul_ofSection]

/-- For a morphism `f : X ⟶ S`, the linear map `pullbackSections` sends a section of `J` over `V` to
its pullback, a section over `f⁻¹(V)` of the pullback of `J`. -/
theorem pullbackSections_apply (m : Γ(J, V)) :
    pullbackSections f V J m = ofSection _ (pull f le_rfl J m) := rfl

/-- Let `f : X ⟶ S` be a morphism of schemes, `J` a quasi-coherent sheaf of modules on `S` and `V`
an affine open subset of `S`. The sections of the pullback of `J` over an affine open subset
`W ≤ f⁻¹(V)` are `Γ(J, V) ⊗ Γ(X, W)`, through `pullbackSections`. -/
theorem bijective_coefficientMap_pullbackSections (hJ : SheafOfModules.IsQuasicoherent
    (R := S.ringCatSheaf) J) (hV : IsAffineOpen V) {W : X.Opens} (hW : W ≤ f ⁻¹ᵁ V)
    (hW' : IsAffineOpen W) : Function.Bijective (coefficientMap (pullbackSections f V J) hW) := by
  let g := f.appLE V W hW
  have hJ' : qc _ ((restrictFunctor hV.fromSpec).obj J) :=
    (qc_iff _).2 (isQuasicoherent_restrictFunctor hV.fromSpec J)
  have h1 : hV.fromSpec ''ᵁ ⊤ = V := by
    rw [Scheme.Hom.image_top_eq_opensRange, hV.opensRange_fromSpec]
  have h2 : hW'.fromSpec ''ᵁ ⊤ = W := by
    rw [Scheme.Hom.image_top_eq_opensRange, hW'.opensRange_fromSpec]
  obtain ⟨M, e, δ, he, hδ⟩ := exists_equiv_aux f J g hV.fromSpec hW'.fromSpec
    (IsAffineOpen.SpecMap_appLE_fromSpec f hV hW' hW) hJ' h1 h2 hW
  let _ := g.hom.toAlgebra
  let e' : Γ(J, V) ≃ₗ[Γ(S, V)] M :=
    { e with map_smul' := fun r m ↦ he r r (fromSpec_section hV h1.symm r) m }
  let n : SectionsOver f V (structureModule X) hW ≃ₗ[Γ(S, V)] Γ(X, W) :=
    { toFunction hW with map_smul' := fun r x ↦ SectionsOver.toFunction_smul hW r x }
  let d : SectionsOver f V ((pullback f).obj J) hW ≃+ Γ(X, W) ⊗[Γ(S, V)] M :=
    (ofSection hW).symm.trans δ
  have hpull : ∀ m : Γ(J, V), restr _ hW (pull f le_rfl J m) = pull f hW J m := fun m ↦
    (congr($(((pullback f).obj J).presheaf.map_comp (homOfLE (le_refl (f ⁻¹ᵁ V))).op
      (homOfLE hW).op) (((pullbackPushforwardAdjunction f).unit.app J).app V m))).symm
  have key : ∀ x, d (coefficientMap (pullbackSections f V J) hW x) =
      TensorProduct.comm _ _ _ (TensorProduct.congr e' n x) := by
    intro x
    induction x with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul m c =>
      rw [coefficientMap_tmul, coefficientRestr, LinearMap.comp_apply, pullbackSections_apply,
        SectionsOver.restrict_ofSection, AddEquiv.symm_apply_apply, hpull,
        TensorProduct.congr_tmul, TensorProduct.comm_tmul]
      exact hδ _ _ (fromSpec_section hW' h2.symm (toFunction hW c)) m
  refine (Function.Bijective.of_comp_iff' d.bijective _).mp ?_
  have h3 : d ∘ coefficientMap (pullbackSections f V J) hW =
      (TensorProduct.comm _ _ _) ∘ (TensorProduct.congr e' n) := funext key
  rw [h3]
  exact (LinearEquiv.bijective _).comp (LinearEquiv.bijective _)

end Pullback

end AlgebraicGeometry.Scheme.Modules
