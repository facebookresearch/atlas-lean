/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import MathlibExt.Algebra.Homology.DerivedCategory.DerivedAdjunction
public import MathlibExt.Algebra.Homology.Functor
public import MathlibExt.AlgebraicGeometry.FourierMukai.Internal.AffineHypercohomology
public import MathlibExt.AlgebraicGeometry.FourierMukai.Internal.Sections
public import MathlibExt.AlgebraicGeometry.SphericalTwists.KernelComparison

/-!
# Affine models of complexes of module sheaves

For an affine open subset `V` of a scheme `X`, a morphism from a complex `K` of `Γ(X, V)`-modules to
the sections over `V` of a complex `F` of module sheaves is a model of `F` if it induces a
quasi-isomorphism from the complex of sheaves associated to `K` to the restriction of `F` to the
affine chart (`IsModel`). If the ring map induced by a morphism of schemes between affine open
subsets is flat, extension of scalars along this map turns a model of a complex into a model of its
pullback (`IsModel.pullback`). The sections over `V` of a K-injective complex with injective terms
and quasi-coherent cohomology are a model of this complex (`isModel_id`). Quasi-isomorphisms are
tested on sections over small open subsets (`quasiIso_of_sections`) and on affine charts
(`quasiIso_of_chart`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
  HomologicalComplex TensorProduct

universe u

namespace MathlibExt.AlgebraicGeometry.FourierMukai.Internal

open PullbackSections FlatBaseChange CoherentClosure AffineVanishing AffineCoefficientModules
  DerivedAdjunction SectionExt
open KernelComparison (PC)

noncomputable section

section ScalarExtension

/-- The canonical map to an extension of scalars, on elements. -/
def oneT {A B : CommRingCat.{u}} (φ : A ⟶ B) (N : ModuleCat.{u} A) (y : N) :
    (ModuleCat.extendScalars φ.hom).obj N :=
  (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app N y

/-- A map out of an extension of scalars is bijective if it restricts to a base change. -/
lemma bijective_of_isBaseChange {A B : CommRingCat.{u}} (φ : A ⟶ B) (N : ModuleCat.{u} A)
    (M : ModuleCat.{u} B) (g : (ModuleCat.extendScalars φ.hom).obj N ⟶ M)
    {l : letI := Module.compHom M φ.hom; N →ₗ[A] M}
    (hl : letI := φ.hom.toAlgebra; letI := Module.compHom M φ.hom
      haveI : IsScalarTower A B M := ⟨fun r s m => mul_smul (φ r) s m⟩
      IsBaseChange B l) (h : ∀ y, g (oneT φ N y) = l y) : Function.Bijective g := by
  let _ := φ.hom.toAlgebra
  let _ := Module.compHom M φ.hom
  have : IsScalarTower A B M := ⟨fun r s m => mul_smul (φ r) s m⟩
  let E : B ⊗[A] N → M := hl.equiv
  let g' : B ⊗[A] N → M := g
  have hg : g' = E := by
    funext x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      exact (map_add g.hom x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add hl.equiv x y).symm)
    | tmul s m =>
      refine Eq.trans ?_ (hl.equiv_tmul s m).symm
      have h2 : (s • oneT φ N m :) =
          (show (ModuleCat.extendScalars φ.hom).obj N from (s ⊗ₜ[A] m : B ⊗[A] N)) := by
        refine (ModuleCat.ExtendScalars.smul_tmul φ.hom s (1 : B) m).trans ?_
        rw [mul_one]
      refine (congrArg g h2).symm.trans ?_
      exact (map_smul g.hom s _).trans (congrArg (s • ·) (h m))
  change Function.Bijective g'
  rw [hg]
  exact hl.equiv.bijective

variable {A B A' B' : CommRingCat.{u}} {a : A ⟶ A'} {b : A ⟶ B} {c : A' ⟶ B'} {d : B ⟶ B'}

/-- The map into the restriction of the extension of scalars. -/
private def bcAux (w : a ≫ c = b ≫ d) (M : ModuleCat.{u} B) :
    (ModuleCat.restrictScalars b.hom).obj M ⟶ (ModuleCat.restrictScalars a.hom).obj
      ((ModuleCat.restrictScalars c.hom).obj ((ModuleCat.extendScalars d.hom).obj M)) :=
  ModuleCat.ofHom (X := (ModuleCat.restrictScalars b.hom).obj M)
    (Y := (ModuleCat.restrictScalars a.hom).obj ((ModuleCat.restrictScalars c.hom).obj
      ((ModuleCat.extendScalars d.hom).obj M)))
    { toFun := fun m => oneT d M m
      map_add' := fun x y => map_add ((ModuleCat.extendRestrictScalarsAdj d.hom).unit.app M).hom x y
      map_smul' := fun r x => by
        refine (map_smul ((ModuleCat.extendRestrictScalarsAdj d.hom).unit.app M).hom
          (b r) x).trans ?_
        have h1 : d (b r) = c (a r) := congr($w r).symm
        exact congrArg (fun s : B' => s • oneT d M x) h1 }

/-- The comparison of extensions of scalars along a commutative square of ring homomorphisms. -/
@[no_expose]
def bcMap (w : a ≫ c = b ≫ d) : ModuleCat.restrictScalars b.hom ⋙ ModuleCat.extendScalars a.hom ⟶
    ModuleCat.extendScalars d.hom ⋙ ModuleCat.restrictScalars c.hom where
  app M := ((ModuleCat.extendRestrictScalarsAdj a.hom).homEquiv _ _).symm (bcAux w M)
  naturality M N f := by
    refine ((ModuleCat.extendRestrictScalarsAdj a.hom).homEquiv_naturality_left_symm _ _).symm.trans
      (Eq.trans ?_ ((ModuleCat.extendRestrictScalarsAdj a.hom).homEquiv_naturality_right_symm _ _))
    refine congrArg _ ?_
    ext x
    exact congr($((ModuleCat.extendRestrictScalarsAdj d.hom).unit.naturality f) x)

/-- The comparison of extensions of scalars along a square, on the canonical elements. -/
lemma bcMap_oneT (w : a ≫ c = b ≫ d) (M : ModuleCat.{u} B) (m : M) :
    (bcMap w).app M (oneT a ((ModuleCat.restrictScalars b.hom).obj M) m) = oneT d M m := by
  have h1 := ((ModuleCat.extendRestrictScalarsAdj a.hom).homEquiv_unit
    (f := (bcMap w).app M)).symm.trans (Equiv.apply_symm_apply _ _)
  exact congr($h1 m)

/-- The comparison `bcMap` is an isomorphism for a pushout square of commutative rings. -/
theorem isIso_bcMap (H : IsPushout a b c d) : IsIso (bcMap H.w) := by
  have h1 : ∀ M, IsIso ((bcMap H.w).app M) := by
    intro M
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    algebraize [a.hom, b.hom, c.hom, d.hom, (a ≫ c).hom]
    have t1 : IsScalarTower A A' B' := .of_algebraMap_eq' rfl
    have t2 : IsScalarTower A B B' := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom H.w)
    have h1 : Algebra.IsPushout A A' B B' := CommRingCat.isPushout_iff_isPushout.1 H
    let _ : Module A M := Module.compHom M b.hom
    have t3 : IsScalarTower A B M := ⟨fun r s m => by
      change (b r * s) • m = b r • s • m
      rw [mul_smul]⟩
    let E := (Algebra.IsPushout.cancelBaseChange A A' B B' M).symm
    let g : A' ⊗[A] M → B' ⊗[B] M := (bcMap H.w).app M
    have hg : g = E := by
      funext x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy =>
        exact (map_add ((bcMap H.w).app M).hom x y).trans
          ((congrArg₂ (· + ·) hx hy).trans (map_add E x y).symm)
      | tmul s m =>
        refine Eq.trans ?_ (Algebra.IsPushout.cancelBaseChange_symm_tmul A A' B B' M s m).symm
        have h2 : (s • oneT a ((ModuleCat.restrictScalars b.hom).obj M) m :) =
            (show (ModuleCat.extendScalars a.hom).obj ((ModuleCat.restrictScalars b.hom).obj M) from
              (s ⊗ₜ[A] m : A' ⊗[A] M)) := by
          refine (ModuleCat.ExtendScalars.smul_tmul (M := (ModuleCat.restrictScalars b.hom).obj M)
            a.hom s (1 : A') m).trans ?_
          rw [mul_one]
          rfl
        refine (congrArg ((bcMap H.w).app M) h2).symm.trans ?_
        refine (map_smul ((bcMap H.w).app M).hom s _).trans ?_
        refine (congrArg (s • ·) (bcMap_oneT H.w M m)).trans ?_
        refine (ModuleCat.ExtendScalars.smul_tmul d.hom (c s) (1 : B') m).trans ?_
        rw [mul_one]
        rfl
    change Function.Bijective g
    rw [hg]
    exact E.bijective
  exact NatIso.isIso_of_isIso_app _

end ScalarExtension

section Pull

variable {T V : Scheme.{u}} (p : T ⟶ V)

/-- The pullback of sections as a natural transformation between functors with values in modules. -/
def pullM {V₀ : V.Opens} {U : T.Opens} (h : U ≤ p ⁻¹ᵁ V₀) {C B : CommRingCat.{u}}
    (ψ : C ⟶ Γ(V, V₀)) (ψ' : B ⟶ Γ(T, U)) (φ : C ⟶ B) (hφ : ψ ≫ p.appLE V₀ U h = φ ≫ ψ') :
    secM V₀ ψ ⟶ Scheme.Modules.pullback p ⋙ secM U ψ' ⋙ ModuleCat.restrictScalars φ.hom where
  app F := ModuleCat.ofHom (X := SecT V₀ ψ F)
    (Y := (ModuleCat.restrictScalars φ.hom).obj
      ((secM U ψ').obj ((Scheme.Modules.pullback p).obj F)))
    { toFun := fun x => pull p h F x
      map_add' := fun x y => map_add (pull p h F) x y
      map_smul' := fun c x => by
        refine (pull_smul p h F (ψ c) x).trans ?_
        exact congrArg (fun r : Γ(T, U) => r • pull p h F x) congr($hφ c) }
  naturality F G f := by
    ext x
    exact (pull_naturality p h f x).symm

variable {T' V' : Scheme.{u}} (q : T' ⟶ T) (p' : T' ⟶ V') (v : V' ⟶ V) (comm : q ≫ p = p' ≫ v)

/-- The two composites of direct images along a commutative square are isomorphic. -/
def pushIso : Scheme.Modules.pushforward p' ⋙ Scheme.Modules.pushforward v ≅
    Scheme.Modules.pushforward q ⋙ Scheme.Modules.pushforward p :=
  Scheme.Modules.pushforwardComp _ _ ≪≫ Scheme.Modules.pushforwardCongr comm.symm ≪≫
    (Scheme.Modules.pushforwardComp _ _).symm

private lemma pushIso_hom_app_apply (G : T'.Modules) (W : V.Opens) (y : Γ(G, p' ⁻¹ᵁ (v ⁻¹ᵁ W)))
    (h : q ⁻¹ᵁ (p ⁻¹ᵁ W) ≤ p' ⁻¹ᵁ (v ⁻¹ᵁ W)) :
    ((pushIso p q p' v comm).hom.app G).app W y = G.presheaf.map (homOfLE h).op y := rfl

/-- The two composites of pullbacks along a commutative square are isomorphic. -/
def swapIso : Scheme.Modules.pullback p ⋙ Scheme.Modules.pullback q ≅
    Scheme.Modules.pullback v ⋙ Scheme.Modules.pullback p' :=
  Adjunction.leftAdjointUniq
    ((Scheme.Modules.pullbackPushforwardAdjunction p).comp
      (Scheme.Modules.pullbackPushforwardAdjunction q))
    (((Scheme.Modules.pullbackPushforwardAdjunction v).comp
      (Scheme.Modules.pullbackPushforwardAdjunction p')).ofNatIsoRight
        (pushIso p q p' v comm))

private lemma pull_pull {W : V.Opens} {U : T.Opens} {O : T'.Opens} (h : U ≤ p ⁻¹ᵁ W)
    (h' : O ≤ q ⁻¹ᵁ U) (h'' : O ≤ q ⁻¹ᵁ (p ⁻¹ᵁ W)) (F : V.Modules) (x : Γ(F, W)) :
    pull q h' _ (pull p h F x) =
      ((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback p).obj F)).presheaf.map
        (homOfLE h'').op ((((Scheme.Modules.pullbackPushforwardAdjunction p).comp
          (Scheme.Modules.pullbackPushforwardAdjunction q)).unit.app F).app W x) := by
  have h1 := pull_res q (U := p ⁻¹ᵁ W) (V := q ⁻¹ᵁ (p ⁻¹ᵁ W)) le_rfl h' h h''
    ((Scheme.Modules.pullback p).obj F)
    (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app W x)
  refine h1.symm.trans (congrArg _ ?_)
  exact congr($(((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback p).obj
    F)).presheaf.map_id _) _)

/-- The isomorphism of a commutative square on pulled back sections. -/
private lemma swapIso_pull {W : V.Opens} {U : T.Opens} {U' : V'.Opens} {O : T'.Opens}
    (h : U ≤ p ⁻¹ᵁ W) (h' : O ≤ q ⁻¹ᵁ U) (k : U' ≤ v ⁻¹ᵁ W) (k' : O ≤ p' ⁻¹ᵁ U') (F : V.Modules)
    (x : Γ(F, W)) :
    ((swapIso p q p' v comm).hom.app F).app O (pull q h' _ (pull p h F x)) =
      pull p' k' _ (pull v k F x) := by
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app
    ((Scheme.Modules.pullbackPushforwardAdjunction p).comp
      (Scheme.Modules.pullbackPushforwardAdjunction q))
    (((Scheme.Modules.pullbackPushforwardAdjunction v).comp
      (Scheme.Modules.pullbackPushforwardAdjunction p')).ofNatIsoRight
        (pushIso p q p' v comm)) F
  have h2 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c W) h1) x)
  rw [unit_ofNatIsoRight] at h2
  have e₀ : q ⁻¹ᵁ (p ⁻¹ᵁ W) ≤ p' ⁻¹ᵁ (v ⁻¹ᵁ W) := by
    have h4 : (q ≫ p) ⁻¹ᵁ W = (p' ≫ v) ⁻¹ᵁ W := by rw [comm]
    exact h4.le
  have e₁ : O ≤ q ⁻¹ᵁ (p ⁻¹ᵁ W) := h'.trans (q.preimage_mono h)
  have e₂ : O ≤ p' ⁻¹ᵁ (v ⁻¹ᵁ W) := k'.trans (p'.preimage_mono k)
  rw [pull_pull p q h h' e₁, pull_pull v p' k k' e₂]
  let κ := (swapIso p q p' v comm).hom.app F
  have h3 := congr($(κ.mapPresheaf.naturality (homOfLE e₁).op)
    ((((Scheme.Modules.pullbackPushforwardAdjunction p).comp
          (Scheme.Modules.pullbackPushforwardAdjunction q)).unit.app F).app W x))
  refine h3.trans ?_
  refine (congrArg (((Scheme.Modules.pullback p').obj ((Scheme.Modules.pullback v).obj
    F)).presheaf.map (homOfLE e₁).op) h2).trans ?_
  refine (congrArg (((Scheme.Modules.pullback p').obj ((Scheme.Modules.pullback v).obj
    F)).presheaf.map (homOfLE e₁).op) (pushIso_hom_app_apply p q p' v comm _ W _ e₀)).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).symm.trans ?_
  exact (congr($(((Scheme.Modules.pullback p').obj ((Scheme.Modules.pullback v).obj
    F)).presheaf.map_comp _ _) _)).symm

end Pull

section OpenImmersion

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

/-- Pullback of sections along an open immersion, in terms of the restriction functor. -/
private lemma pull_eq_restrict {W : Y.Opens} {V : X.Opens} (h : W ≤ j ⁻¹ᵁ V) (h' : j ''ᵁ W ≤ V)
    (F : X.Modules) (x : Γ(F, V)) : pull j h F x =
      ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app F).app W
        (F.presheaf.map (homOfLE h').op x) := by
  let e := (Scheme.Modules.restrictFunctorIsoPullback j).hom.app F
  have h1 : ((Scheme.Modules.restrictAdjunction j).unit.app F :
      F ⟶ (Scheme.Modules.pushforward j).obj ((Scheme.Modules.restrictFunctor j).obj F)) ≫
      (Scheme.Modules.pushforward j).map e =
        (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app F :=
    Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction j)
      (Scheme.Modules.pullbackPushforwardAdjunction j) F
  have h2 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c V) h1) x)
  refine (congrArg (((Scheme.Modules.pullback j).obj F).presheaf.map (homOfLE h).op)
    h2.symm).trans ?_
  have h3 := congr($(e.mapPresheaf.naturality (homOfLE h).op)
    (F.presheaf.map (homOfLE (j.image_preimage_le V)).op x))
  refine h3.symm.trans (congrArg (e.app W) ?_)
  exact (congr($(F.presheaf.map_comp (homOfLE (j.image_preimage_le V)).op
    (homOfLE (j.image_mono h)).op) x)).symm

/-- Pullback of sections along an open immersion `j` is bijective from `j(W)` to `W`. -/
lemma pull_bijective_openImmersion {W : Y.Opens} {V : X.Opens} (h : W ≤ j ⁻¹ᵁ V)
    (hW : j ''ᵁ W = V) (F : X.Modules) : Function.Bijective (pull j h F) := by
  have h1 : IsIso (((Scheme.Modules.restrictFunctorIsoPullback j).hom.app F).app W) :=
    inferInstance
  have h2 : IsIso (homOfLE hW.le) := ⟨homOfLE hW.ge, rfl, rfl⟩
  have h3 : IsIso (F.presheaf.map (homOfLE hW.le).op) := inferInstance
  have h4 := ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.restrictFunctorIsoPullback j).hom.app F).app W)
  have h5 := ConcreteCategory.bijective_of_isIso (F.presheaf.map (homOfLE hW.le).op)
  constructor
  · intro x y hxy
    rw [pull_eq_restrict j h hW.le, pull_eq_restrict j h hW.le] at hxy
    exact h5.1 (h4.1 hxy)
  · intro z
    obtain ⟨y, hy⟩ := h4.2 z
    obtain ⟨x, hx⟩ := h5.2 y
    exact ⟨x, by rw [pull_eq_restrict j h hW.le, hx, hy]⟩

end OpenImmersion

section Chart

variable {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)

/-- **Sections over an affine open subset and the affine chart.** -/
private def chart : secM V (𝟙 Γ(X, V)) ⟶
    Scheme.Modules.pullback hV.fromSpec ⋙ moduleSpecΓFunctor (R := Γ(X, V)) where
  app F := ModuleCat.ofHom (X := SecT V (𝟙 Γ(X, V)) F)
    (Y := moduleSpecΓFunctor.obj ((Scheme.Modules.pullback hV.fromSpec).obj F))
    { toFun := fun x => pull hV.fromSpec hV.fromSpec_preimage_self.ge F x
      map_add' := fun x y => map_add (pull hV.fromSpec hV.fromSpec_preimage_self.ge F) x y
      map_smul' := fun c x => by
        refine (pull_smul hV.fromSpec hV.fromSpec_preimage_self.ge F c x).trans ?_
        refine Eq.trans ?_ (Scheme.Modules.smul_Spec_def c _).symm
        refine congrArg (fun r : Γ(Spec Γ(X, V), ⊤) =>
          r • pull hV.fromSpec hV.fromSpec_preimage_self.ge F x) ?_
        rw [Scheme.Hom.appLE, hV.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
        rfl }
  naturality F G f := by
    ext x
    exact (pull_naturality hV.fromSpec hV.fromSpec_preimage_self.ge f x).symm

private lemma chart_bijective (F : X.Modules) :
    Function.Bijective (pull hV.fromSpec hV.fromSpec_preimage_self.ge F) :=
  pull_bijective_openImmersion hV.fromSpec hV.fromSpec_preimage_self.ge
    (by rw [Scheme.Hom.image_top_eq_opensRange, hV.opensRange_fromSpec]) F

/-- The comparison of sections over an affine open subset with the chart is an isomorphism. -/
private instance isIso_chart : IsIso (chart hV) := by
  have : ∀ F, IsIso ((chart hV).app F) := fun F =>
    (ConcreteCategory.isIso_iff_bijective _).2 (chart_bijective hV F)
  exact NatIso.isIso_of_isIso_app _

variable {M M' : ModuleCat.{u} Γ(X, V)} {A A' : X.Modules}

/-- The morphism on the chart from the sheaf associated to `M` to `A` given by `M ⟶ Γ(A, V)`. -/
@[no_expose]
def theta₀ (m : M ⟶ (secM V (𝟙 _)).obj A) :
    (tilde.functor _).obj M ⟶ (Scheme.Modules.pullback hV.fromSpec).obj A :=
  (tilde.adjunction.homEquiv _ _).symm (m ≫ (chart hV).app A)

/-- The passage `theta₀` from sections to the affine chart is natural in the module. -/
lemma theta₀_comp_left (u : M' ⟶ M) (m : M ⟶ (secM V (𝟙 _)).obj A) :
    theta₀ hV (u ≫ m) = (tilde.functor _).map u ≫ theta₀ hV m := by
  rw [theta₀, Category.assoc, Adjunction.homEquiv_naturality_left_symm]
  rfl

/-- The passage `theta₀` from sections to the affine chart is natural in the module sheaf. -/
lemma theta₀_comp_right (m : M ⟶ (secM V (𝟙 _)).obj A) (a : A ⟶ A') :
    theta₀ hV (m ≫ (secM V (𝟙 _)).map a) =
      theta₀ hV m ≫ (Scheme.Modules.pullback hV.fromSpec).map a := by
  rw [theta₀, Category.assoc, (chart hV).naturality, ← Category.assoc]
  exact Adjunction.homEquiv_naturality_right_symm _ _ _

/-- Characterisation of `theta₀` on sections. -/
private lemma eq_theta₀_iff (m : M ⟶ (secM V (𝟙 _)).obj A)
    (f : (tilde.functor _).obj M ⟶ (Scheme.Modules.pullback hV.fromSpec).obj A) :
    f = theta₀ hV m ↔
      ∀ x : M, f.app ⊤ (tilde.toOpen M ⊤ x) =
        pull hV.fromSpec hV.fromSpec_preimage_self.ge A (m x) := by
  rw [theta₀, Equiv.eq_symm_apply, Adjunction.homEquiv_unit]
  constructor
  · intro h x
    exact congr($h x)
  · intro h
    ext x
    exact h x

/-- The values of `theta₀` on the global sections given by elements of the module. -/
lemma theta₀_toOpen (m : M ⟶ (secM V (𝟙 _)).obj A) (x : M) :
    (theta₀ hV m).app ⊤ (tilde.toOpen M ⊤ x) =
      pull hV.fromSpec hV.fromSpec_preimage_self.ge A (m x) :=
  (eq_theta₀_iff hV m _).1 rfl x

section Complex

variable {K K' : CochainComplex (ModuleCat.{u} Γ(X, V)) ℤ} {F G : CochainComplex X.Modules ℤ}

/-- The functor of sections over `V`, on complexes. -/
abbrev secMC (V : X.Opens) : CochainComplex X.Modules ℤ ⥤ CochainComplex (ModuleCat Γ(X, V)) ℤ :=
  (secM V (𝟙 _)).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The associated sheaf functor on complexes. -/
abbrev tildeC (R : CommRingCat.{u}) :
    CochainComplex (ModuleCat R) ℤ ⥤ CochainComplex (Spec R).Modules ℤ :=
  (tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The restriction to the affine chart, on complexes. -/
abbrev chartC : CochainComplex X.Modules ℤ ⥤ CochainComplex (Spec Γ(X, V)).Modules ℤ :=
  (Scheme.Modules.pullback hV.fromSpec).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The passage `theta₀` from sections to the affine chart, on complexes. -/
def theta (m : K ⟶ (secMC V).obj F) : (tildeC _).obj K ⟶ (chartC hV).obj F where
  f n := theta₀ hV (m.f n)
  comm' i j _ := by
    change theta₀ hV (m.f i) ≫ (Scheme.Modules.pullback hV.fromSpec).map (F.d i j) =
      (tilde.functor _).map (K.d i j) ≫ theta₀ hV (m.f j)
    rw [← theta₀_comp_right, ← theta₀_comp_left]
    exact congrArg (theta₀ hV) (m.comm i j)

private lemma theta_comp_left (u : K' ⟶ K) (m : K ⟶ (secMC V).obj F) :
    theta hV (u ≫ m) = (tildeC _).map u ≫ theta hV m := by
  ext n : 1
  exact theta₀_comp_left hV (u.f n) (m.f n)

/-- The passage `theta` from complexes of sections to the affine chart is natural in the sheaves. -/
lemma theta_comp_right (m : K ⟶ (secMC V).obj F) (a : F ⟶ G) :
    theta hV (m ≫ (secMC V).map a) = theta hV m ≫ (chartC hV).map a := by
  ext n : 1
  exact theta₀_comp_right hV (m.f n) (a.f n)

/-- A morphism `m : K ⟶ Γ(F, V)` is a model of `F` if `theta hV m` is a quasi-isomorphism. -/
def IsModel (m : K ⟶ (secMC V).obj F) : Prop := QuasiIso (theta hV m)

variable {hV}

/-- The composite of a model with a quasi-isomorphism of complexes of module sheaves is a model. -/
theorem IsModel.comp_right {m : K ⟶ (secMC V).obj F} (hm : IsModel hV m) (a : F ⟶ G)
    [QuasiIso a] : IsModel hV (m ≫ (secMC V).map a) := by
  have : QuasiIso (theta hV m) := hm
  rw [IsModel, theta_comp_right]
  infer_instance

/-- The composite of a quasi-isomorphism of complexes of modules with a model is a model. -/
theorem IsModel.comp_left {m : K ⟶ (secMC V).obj F} (hm : IsModel hV m) (u : K' ⟶ K)
    [QuasiIso u] : IsModel hV (u ≫ m) := by
  have : QuasiIso (theta hV m) := hm
  rw [IsModel, theta_comp_left]
  infer_instance

/-- A morphism of models that covers a quasi-isomorphism `F ⟶ G` is a quasi-isomorphism. -/
theorem IsModel.quasiIso {m : K ⟶ (secMC V).obj F} (hm : IsModel hV m) {m' : K' ⟶ (secMC V).obj G}
    (hm' : IsModel hV m') (u : K ⟶ K') (a : F ⟶ G) [QuasiIso a]
    (h : u ≫ m' = m ≫ (secMC V).map a) : QuasiIso u := by
  have h1 : QuasiIso (theta hV m) := hm
  have h2 : QuasiIso (theta hV m') := hm'
  have h3 : (tildeC _).map u ≫ theta hV m' = theta hV m ≫ (chartC hV).map a := by
    rw [← theta_comp_left, h, theta_comp_right]
  have h4 : QuasiIso ((tildeC _).map u ≫ theta hV m') := by
    rw [h3]
    infer_instance
  have h5 : QuasiIso ((tildeC _).map u) := quasiIso_of_comp_right _ (theta hV m')
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology u (tilde.functor _)).1 h5

/-- If a quasi-isomorphism of models covers `a`, then `a` is a quasi-isomorphism on the chart. -/
theorem IsModel.quasiIso_chart {m : K ⟶ (secMC V).obj F} (hm : IsModel hV m)
    {m' : K' ⟶ (secMC V).obj G} (hm' : IsModel hV m') (u : K ⟶ K') [QuasiIso u] (a : F ⟶ G)
    (h : u ≫ m' = m ≫ (secMC V).map a) : QuasiIso ((chartC hV).map a) := by
  have h1 : QuasiIso (theta hV m) := hm
  have h2 : QuasiIso (theta hV m') := hm'
  have h3 : (tildeC _).map u ≫ theta hV m' = theta hV m ≫ (chartC hV).map a := by
    rw [← theta_comp_left, h, theta_comp_right]
  have h4 : QuasiIso (theta hV m ≫ (chartC hV).map a) := by
    rw [← h3]
    infer_instance
  exact quasiIso_of_comp_left (theta hV m) _

end Complex

end Chart

section ModelPullback

variable {T V : Scheme.{u}} (p : T ⟶ V) {V₀ : V.Opens} {U : T.Opens} (hV : IsAffineOpen V₀)
  (hU : IsAffineOpen U) (h : U ≤ p ⁻¹ᵁ V₀)

/-- The pullback of sections between affine open subsets. -/
private abbrev pullA : secM V₀ (𝟙 _) ⟶ Scheme.Modules.pullback p ⋙ secM U (𝟙 _) ⋙
    ModuleCat.restrictScalars (p.appLE V₀ U h).hom :=
  pullM p h (𝟙 _) (𝟙 _) (p.appLE V₀ U h) (by rw [Category.id_comp, Category.comp_id])

variable {N : ModuleCat.{u} Γ(V, V₀)} {K : V.Modules}

/-- The extension of scalars of a linear map to the sections over an affine open subset. -/
private def ext₀ (n : N ⟶ (secM V₀ (𝟙 _)).obj K) :
    (ModuleCat.extendScalars (p.appLE V₀ U h).hom).obj N ⟶
      (secM U (𝟙 _)).obj ((Scheme.Modules.pullback p).obj K) :=
  ((ModuleCat.extendRestrictScalarsAdj (p.appLE V₀ U h).hom).homEquiv _ _).symm
    (n ≫ (pullA p h).app K)

/-- The values of `ext₀` on the canonical elements are pullbacks of sections. -/
private lemma ext₀_unit (n : N ⟶ (secM V₀ (𝟙 _)).obj K) (y : N) :
    ext₀ p h n (oneT (p.appLE V₀ U h) N y) =
      pull p h K (n y) := by
  have h1 := ((ModuleCat.extendRestrictScalarsAdj (p.appLE V₀ U h).hom).homEquiv_unit
    (f := ext₀ p h n)).symm.trans (Equiv.apply_symm_apply _ _)
  exact congr($h1 y)

/-- Morphisms out of the sheaf associated to an extension of scalars. -/
private lemma tilde_ext_hom_ext {A B : CommRingCat.{u}} (φ : A ⟶ B) {N : ModuleCat.{u} A}
    {G : (Spec B).Modules}
    (f g : (tilde.functor B).obj ((ModuleCat.extendScalars φ.hom).obj N) ⟶ G)
    (hfg : ∀ y : N, f.app ⊤ (tilde.toOpen _ ⊤ (oneT φ N y)) =
      g.app ⊤ (tilde.toOpen _ ⊤ (oneT φ N y))) :
    f = g := by
  apply ((scalarTildeAdjunction φ).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext y
  exact hfg y

private lemma theta₀_ext₀ (n : N ⟶ (secM V₀ (𝟙 _)).obj K) :
    theta₀ hU (ext₀ p h n) = (pullbackTildeIso (p.appLE V₀ U h)).inv.app N ≫
      (Scheme.Modules.pullback (Spec.map (p.appLE V₀ U h))).map (theta₀ hV n) ≫
        (swapIso hV.fromSpec (Spec.map (p.appLE V₀ U h)) hU.fromSpec p
          (hV.SpecMap_appLE_fromSpec p hU h)).hom.app K := by
  let φ := p.appLE V₀ U h
  apply tilde_ext_hom_ext
  intro y
  have h0 : (theta₀ hU (ext₀ p h n)).app ⊤ (tilde.toOpen _ ⊤ (oneT φ N y)) =
      pull hU.fromSpec hU.fromSpec_preimage_self.ge _ (pull p h K (n y)) :=
    (theta₀_toOpen hU (ext₀ p h n) (oneT φ N y)).trans
      (congrArg (pull hU.fromSpec hU.fromSpec_preimage_self.ge _) (ext₀_unit p h n y))
  refine h0.trans ?_
  have h1 := congr($(pullbackTildeIso_unit φ N) y)
  let x := pullTop φ ((tilde.functor _).obj N) (tilde.toOpen N ⊤ y)
  have h2 : ((pullbackTildeIso φ).inv.app N).app ⊤ (tilde.toOpen _ ⊤ (oneT φ N y)) = x := by
    have h3 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c ⊤)
      ((pullbackTildeIso φ).hom_inv_id_app N)) x)
    refine Eq.trans ?_ h3
    exact (congrArg (((pullbackTildeIso φ).inv.app N).app ⊤) h1).symm
  have ht : (⊤ : (Spec Γ(T, U)).Opens) ≤ Spec.map φ ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have h4 : x = pull (Spec.map φ) ht ((tilde.functor _).obj N)
      (tilde.toOpen N ⊤ y) :=
    congr($(((Scheme.Modules.pullback (Spec.map φ)).obj
      ((tilde.functor _).obj N)).presheaf.map_id _) x).symm
  have h5 : ((Scheme.Modules.pullback (Spec.map φ)).map (theta₀ hV n)).app ⊤ x =
      pull (Spec.map φ) ht _ (pull hV.fromSpec hV.fromSpec_preimage_self.ge K (n y)) := by
    refine (congrArg (((Scheme.Modules.pullback (Spec.map φ)).map (theta₀ hV n)).app ⊤)
      h4).trans ?_
    refine (pull_naturality (Spec.map φ) ht (theta₀ hV n) (tilde.toOpen N ⊤ y)).trans ?_
    exact congrArg (pull (Spec.map φ) ht _) (theta₀_toOpen hV n y)
  symm
  refine (congrArg (fun z => ((swapIso hV.fromSpec (Spec.map φ) hU.fromSpec p
    (hV.SpecMap_appLE_fromSpec p hU h)).hom.app K).app ⊤
      (((Scheme.Modules.pullback (Spec.map φ)).map (theta₀ hV n)).app ⊤ z)) h2).trans ?_
  refine (congrArg (((swapIso hV.fromSpec (Spec.map φ) hU.fromSpec p
    (hV.SpecMap_appLE_fromSpec p hU h)).hom.app K).app ⊤) h5).trans ?_
  exact swapIso_pull _ _ _ _ _ _ _ _ _ _ _

/-- Extension of scalars is additive. -/
instance instAdditiveExtendScalars {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    (ModuleCat.extendScalars.{u, u, u} φ.hom).Additive :=
  TensorSheaf.additive_of_isLeftAdjoint _

variable {hV} {N : CochainComplex (ModuleCat.{u} Γ(V, V₀)) ℤ} {K : CochainComplex V.Modules ℤ}

/-- The extension of scalars of complexes. -/
abbrev extC {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    CochainComplex (ModuleCat.{u} A) ℤ ⥤ CochainComplex (ModuleCat.{u} B) ℤ :=
  (ModuleCat.extendScalars φ.hom).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The restriction of scalars of complexes. -/
abbrev resC {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    CochainComplex (ModuleCat.{u} B) ℤ ⥤ CochainComplex (ModuleCat.{u} A) ℤ :=
  (ModuleCat.restrictScalars φ.hom).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The morphism `(extC φ).obj N ⟶ M` that corresponds to a morphism `N ⟶ (resC φ).obj M`. -/
def extDesc {A B : CommRingCat.{u}} (φ : A ⟶ B) {N : CochainComplex (ModuleCat.{u} A) ℤ}
    {M : CochainComplex (ModuleCat.{u} B) ℤ} (b : N ⟶ (resC φ).obj M) : (extC φ).obj N ⟶ M :=
  ((adjC (ModuleCat.extendRestrictScalarsAdj φ.hom)).homEquiv N M).symm b

/-- The values of `extDesc` on the canonical elements. -/
lemma extDesc_f_oneT {A B : CommRingCat.{u}} (φ : A ⟶ B) {N : CochainComplex (ModuleCat.{u} A) ℤ}
    {M : CochainComplex (ModuleCat.{u} B) ℤ} (b : N ⟶ (resC φ).obj M) (n : ℤ) (y : N.X n) :
    (extDesc φ b).f n (oneT φ (N.X n) y) = b.f n y := by
  have h1 : (extDesc φ b).f n = (ModuleCat.extendScalars φ.hom).map (b.f n) ≫
      (ModuleCat.extendRestrictScalarsAdj φ.hom).counit.app (M.X n) := by
    rw [extDesc, Adjunction.homEquiv_counit]
    rfl
  rw [h1]
  exact (congrArg ((ModuleCat.extendRestrictScalarsAdj φ.hom).counit.app (M.X n))
    (ModuleCat.ExtendScalars.map_tmul φ.hom (b.f n) 1 y)).trans
      (ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul φ.hom (M.X n) _)

/-- The extension of scalars of a morphism from a complex of modules to a complex of sections. -/
@[no_expose]
def extM (n : N ⟶ (secMC V₀).obj K) :
    (extC (p.appLE V₀ U h)).obj N ⟶ (secMC U).obj ((PC p).obj K) :=
  ((adjC (ModuleCat.extendRestrictScalarsAdj (p.appLE V₀ U h).hom)).homEquiv _
    ((secMC U).obj ((PC p).obj K))).symm
    (n ≫ (NatTrans.mapHomologicalComplex (pullA p h) (ComplexShape.up ℤ)).app K)

/-- The components of `extM`. -/
private lemma extM_f (n : N ⟶ (secMC V₀).obj K) (i : ℤ) : (extM p h n).f i = ext₀ p h (n.f i) := by
  rw [extM, ext₀, Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  rfl

/-- The values of `extM` on the canonical elements are pullbacks of sections. -/
lemma extM_f_oneT (n : N ⟶ (secMC V₀).obj K) (i : ℤ) (y : N.X i) :
    (extM p h n).f i (oneT (p.appLE V₀ U h) (N.X i) y) = pull p h (K.X i) (n.f i y) := by
  rw [extM_f]
  exact ext₀_unit p h (n.f i) y

/-- If `Γ(T, U)` is flat over `Γ(V, V₀)`, the extension of a model is a model of the pullback. -/
theorem IsModel.pullback
    (hφ : (p.appLE V₀ U h).hom.Flat) {n : N ⟶ (secMC V₀).obj K} (hn : IsModel hV n) :
    IsModel hU (extM p h n) := by
  have h0 : Flat (Spec.map (p.appLE V₀ U h)) := Flat.SpecMap_iff.2 hφ
  have h1 : theta hU (extM p h n) =
      (NatIso.mapHomologicalComplex (pullbackTildeIso (p.appLE V₀ U h)) _).inv.app N ≫
        (PC (Spec.map (p.appLE V₀ U h))).map (theta hV n) ≫
          (NatIso.mapHomologicalComplex (swapIso hV.fromSpec (Spec.map (p.appLE V₀ U h)) hU.fromSpec
            p (hV.SpecMap_appLE_fromSpec p hU h)) _).hom.app K := by
    ext i : 1
    refine (congrArg (theta₀ hU) (extM_f p h n i)).trans ?_
    exact theta₀_ext₀ p hV hU h (n.f i)
  have h2 : QuasiIso (theta hV n) := hn
  have h3 : QuasiIso ((PC (Spec.map (p.appLE V₀ U h))).map (theta hV n)) := inferInstance
  rw [IsModel, h1]
  infer_instance

end ModelPullback

section LocalCriteria

variable {X : Scheme.{u}}

/-- A complex of module sheaves is acyclic if its sections over arbitrarily small open subsets are
exact. -/
private lemma acyclic_of_sections (E : CochainComplex X.Modules ℤ) (h : ∀ (U : X.Opens), ∀ x ∈ U,
    ∃ W : X.Opens, W ≤ U ∧ x ∈ W ∧ ∀ (n : ℤ) (s : Γ(E.X n, W)), (E.d n (n + 1)).app W s = 0 →
      ∃ t : Γ(E.X (n - 1), W), (E.d (n - 1) n).app W t = s) : E.Acyclic := by
  intro n
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.exact_iff_epi_kernel_lift, Scheme.Modules.Hom.epi_iff_locallySurjective]
  intro U s x hx
  obtain ⟨W, hWU, hxW, hW⟩ := h U x hx
  refine ⟨W, hWU, hxW, ?_⟩
  let S := E.sc' (n - 1) n (n + 1)
  let s' : Γ(kernel S.g, W) := (kernel S.g).presheaf.map (homOfLE hWU).op s
  have h1 : (E.d n (n + 1)).app W ((kernel.ι S.g).app W s') = 0 :=
    congr($(congrArg (fun c => Scheme.Modules.Hom.app c W) (kernel.condition S.g)) s')
  obtain ⟨t, ht⟩ := hW n _ h1
  refine ⟨t, injective_app_of_mono (kernel.ι S.g) W ?_⟩
  refine Eq.trans ?_ ht
  exact congr($(congrArg (fun c => Scheme.Modules.Hom.app c W) (kernel.lift_ι S.g S.f S.zero)) t)

/-- A morphism of complexes is a quasi-isomorphism if it is one on sections over an open basis. -/
theorem quasiIso_of_sections {F G : CochainComplex X.Modules ℤ} (φ : F ⟶ G)
    (h : ∀ (U : X.Opens), ∀ x ∈ U, ∃ W : X.Opens, W ≤ U ∧ x ∈ W ∧ ∃ (A : CommRingCat.{u})
      (ψ : A ⟶ Γ(X, W)), QuasiIso (((secM W ψ).mapHomologicalComplex (ComplexShape.up ℤ)).map φ)) :
    QuasiIso φ := by
  rw [RightDerivedKInjective.quasiIso_iff_acyclic_mappingCone]
  apply acyclic_of_sections
  intro U x hx
  obtain ⟨W, hWU, hxW, A, ψ, hW⟩ := h U x hx
  refine ⟨W, hWU, hxW, fun n s hs => ?_⟩
  have h1 := (RightDerivedKInjective.quasiIso_iff_acyclic_mappingCone _).1 hW n
  have h2 := h1.of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso φ (secM W ψ)).symm
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h2
  exact h2 s hs

private lemma isZero_of_locally (H : X.Modules) (h : ∀ (U : X.Opens) (s : Γ(H, U)), ∀ x ∈ U,
    ∃ (W : X.Opens) (i : W ≤ U), x ∈ W ∧ H.presheaf.map (homOfLE i).op s = 0) : IsZero H := by
  have h1 : Epi (0 : H ⟶ H) := by
    rw [Scheme.Modules.Hom.epi_iff_locallySurjective]
    intro U s x hx
    obtain ⟨W, i, hxW, hW⟩ := h U s x hx
    exact ⟨W, i, hxW, 0, by rw [map_zero, hW]⟩
  exact IsZero.of_epi_eq_zero (0 : H ⟶ H) rfl

private lemma isZero_of_chart (H : X.Modules) (h : ∀ x : X, ∃ (V : X.Opens)
    (hV : IsAffineOpen V), x ∈ V ∧ IsZero ((Scheme.Modules.pullback hV.fromSpec).obj H)) :
    IsZero H := by
  apply isZero_of_locally
  intro U s x hx
  obtain ⟨V, hV, hxV, hz⟩ := h x
  let j := hV.fromSpec
  have h1 : IsZero ((Scheme.Modules.restrictFunctor j).obj H) :=
    hz.of_iso ((Scheme.Modules.restrictFunctorIsoPullback j).app H)
  refine ⟨j ''ᵁ (j ⁻¹ᵁ U), j.image_preimage_le U, ?_, ?_⟩
  · obtain ⟨y, hy⟩ : x ∈ j.opensRange := hV.opensRange_fromSpec.symm ▸ hxV
    subst hy
    exact ⟨y, hx, rfl⟩
  · let t : Γ((Scheme.Modules.restrictFunctor j).obj H, j ⁻¹ᵁ U) :=
      H.presheaf.map (homOfLE (j.image_preimage_le U)).op s
    have h2 : 𝟙 ((Scheme.Modules.restrictFunctor j).obj H) = 0 := h1.eq_of_src _ _
    exact congr($(congrArg (fun c => Scheme.Modules.Hom.app c (j ⁻¹ᵁ U)) h2) t)

/-- A morphism of complexes is a quasi-isomorphism if it is one on the charts of an affine cover. -/
theorem quasiIso_of_chart {F G : CochainComplex X.Modules ℤ} (φ : F ⟶ G)
    (h : ∀ x : X, ∃ (V : X.Opens) (hV : IsAffineOpen V), x ∈ V ∧ QuasiIso ((chartC hV).map φ)) :
    QuasiIso φ := by
  rw [RightDerivedKInjective.quasiIso_iff_acyclic_mappingCone]
  intro n
  rw [exactAt_iff_isZero_homology]
  apply isZero_of_chart
  intro x
  obtain ⟨V, hV, hxV, hφ⟩ := h x
  refine ⟨V, hV, hxV, ?_⟩
  have h1 := (RightDerivedKInjective.quasiIso_iff_acyclic_mappingCone _).1 hφ n
  have h2 := h1.of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso φ
    (Scheme.Modules.pullback hV.fromSpec)).symm
  rw [exactAt_iff_isZero_homology] at h2
  exact h2.of_iso (((CochainComplex.mappingCone φ).sc n).mapHomologyIso
    (Scheme.Modules.pullback hV.fromSpec)).symm

section ModelCriterion

variable {V : X.Opens} (hV : IsAffineOpen V)
  {K : CochainComplex (ModuleCat.{u} Γ(X, V)) ℤ} {F : CochainComplex X.Modules ℤ}
  (m : K ⟶ (secMC V).obj F)

/-- The induced morphism between the cocycles. -/
private def wz (n : ℤ) : (tilde.functor _).obj (K.cycles n) ⟶
    (Scheme.Modules.pullback hV.fromSpec).obj (F.cycles n) :=
  ((K.sc n).mapCyclesIso (tilde.functor _)).inv ≫ cyclesMap (theta hV m) n ≫
    ((F.sc n).mapCyclesIso (Scheme.Modules.pullback hV.fromSpec)).hom

/-- The induced morphism between the cohomology objects. -/
private def wh (n : ℤ) : (tilde.functor _).obj (K.homology n) ⟶
    (Scheme.Modules.pullback hV.fromSpec).obj (F.homology n) :=
  ((K.sc n).mapHomologyIso (tilde.functor _)).inv ≫ homologyMap (theta hV m) n ≫
    ((F.sc n).mapHomologyIso (Scheme.Modules.pullback hV.fromSpec)).hom

private lemma wz_i (n : ℤ) : wz hV m n ≫ (Scheme.Modules.pullback hV.fromSpec).map (F.iCycles n) =
    (tilde.functor _).map (K.iCycles n) ≫ (theta hV m).f n := by
  rw [wz, Category.assoc, Category.assoc, Iso.inv_comp_eq]
  refine (congrArg (cyclesMap (theta hV m) n ≫ ·) ((F.sc n).mapCyclesIso_hom_iCycles
    (Scheme.Modules.pullback hV.fromSpec))).trans ?_
  refine (cyclesMap_i (theta hV m) n).trans ?_
  rw [← Category.assoc]
  exact congrArg (· ≫ (theta hV m).f n) ((K.sc n).mapCyclesIso_hom_iCycles (tilde.functor _)).symm

private lemma wz_π (n : ℤ) : wz hV m n ≫ (Scheme.Modules.pullback hV.fromSpec).map (F.homologyπ n) =
    (tilde.functor _).map (K.homologyπ n) ≫ wh hV m n := by
  rw [wz, wh, Category.assoc, Category.assoc, Iso.inv_comp_eq]
  have h1 := (F.sc n).homologyπ_comp_mapHomologyIso_hom (Scheme.Modules.pullback hV.fromSpec)
  have h2 := (K.sc n).homologyπ_comp_mapHomologyIso_hom (tilde.functor Γ(X, V))
  refine (congrArg (cyclesMap (theta hV m) n ≫ ·) h1.symm).trans ?_
  rw [← Category.assoc]
  refine (congrArg (· ≫ ((F.sc n).mapHomologyIso (Scheme.Modules.pullback hV.fromSpec)).hom)
    (homologyπ_naturality (theta hV m) n).symm).trans ?_
  symm
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ ((K.sc n).mapHomologyIso (tilde.functor _)).inv ≫
    homologyMap (theta hV m) n ≫ ((F.sc n).mapHomologyIso
      (Scheme.Modules.pullback hV.fromSpec)).hom) h2.symm).trans ?_
  rw [Category.assoc, Iso.hom_inv_id_assoc, Category.assoc]
  rfl

/-- **A criterion for affine models.** Let `m` be a morphism from a complex `K` of modules to the
complex of sections over an affine open subset `V` of a complex `F` of module sheaves with
quasi-coherent cohomology sheaves. If the cohomology of `K` maps bijectively to the sections of the
cohomology sheaves of `F`, then `K` is a model of `F` over `V`. -/
private theorem isModel_of_homology (hF : QCoh F)
    (hinj : ∀ (n : ℤ) (x : K.X n), K.d n (n + 1) x = 0 → (F.pOpcycles n).app V (m.f n x) = 0 →
      ∃ y : K.X (n - 1), K.d (n - 1) n y = x)
    (hsurj : ∀ (n : ℤ) (s : Γ(F.homology n, V)), ∃ (x : K.X n) (a : Γ(F.cycles n, V)),
      K.d n (n + 1) x = 0 ∧ (F.iCycles n).app V a = m.f n x ∧ (F.homologyπ n).app V a = s) :
    IsModel hV m := by
  let k := hV.fromSpec
  -- the induced morphism on elements
  have hz : ∀ (n : ℤ) (z : K.cycles n) (a : Γ(F.cycles n, V)),
      (F.iCycles n).app V a = m.f n (K.iCycles n z) →
      (wz hV m n).app ⊤ (tilde.toOpen _ ⊤ z) = pull k hV.fromSpec_preimage_self.ge _ a := by
    intro n z a ha
    have hm : Mono ((Scheme.Modules.pullback k).map (F.iCycles n)) := inferInstance
    apply injective_app_of_mono ((Scheme.Modules.pullback k).map (F.iCycles n)) ⊤
    refine Eq.trans ?_ (pull_naturality k hV.fromSpec_preimage_self.ge (F.iCycles n) a).symm
    refine Eq.trans ?_ (congrArg (pull k hV.fromSpec_preimage_self.ge _) ha).symm
    refine (congr($(congrArg (fun c => Scheme.Modules.Hom.app c ⊤) (wz_i hV m n))
      (tilde.toOpen _ ⊤ z))).trans ?_
    refine (congrArg (((theta hV m).f n).app ⊤)
      congr($(tilde.toOpen_map_app (K.iCycles n) ⊤) z)).trans ?_
    exact theta₀_toOpen hV (m.f n) (K.iCycles n z)
  have hh : ∀ (n : ℤ) (z : K.cycles n) (a : Γ(F.cycles n, V)),
      (F.iCycles n).app V a = m.f n (K.iCycles n z) →
      (wh hV m n).app ⊤ (tilde.toOpen _ ⊤ (K.homologyπ n z)) =
        pull k hV.fromSpec_preimage_self.ge _ ((F.homologyπ n).app V a) := by
    intro n z a ha
    have h1 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c ⊤) (wz_π hV m n))
      (tilde.toOpen _ ⊤ z))
    have h2 : ((tilde.functor _).map (K.homologyπ n)).app ⊤ (tilde.toOpen _ ⊤ z) =
        tilde.toOpen _ ⊤ (K.homologyπ n z) :=
      congr($(tilde.toOpen_map_app (K.homologyπ n) ⊤) z)
    refine (congrArg ((wh hV m n).app ⊤) h2).symm.trans (h1.symm.trans ?_)
    refine (congrArg (((Scheme.Modules.pullback k).map (F.homologyπ n)).app ⊤)
      (hz n z a ha)).trans ?_
    exact pull_naturality k hV.fromSpec_preimage_self.ge (F.homologyπ n) a
  rw [IsModel, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hsπ : Function.Surjective (K.homologyπ n) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hcyc : ∀ x : K.X n, K.d n (n + 1) x = 0 → ∃ z : K.cycles n, K.iCycles n z = x := by
    intro x hx
    let l : ModuleCat.of Γ(X, V) Γ(X, V) ⟶ K.X n :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ x)
    have hl : l ≫ K.d n (n + 1) = 0 := by
      ext
      change K.d n (n + 1) ((1 : Γ(X, V)) • x) = 0
      rw [one_smul, hx]
    refine ⟨K.liftCycles l (n + 1) (by simp) hl (1 : Γ(X, V)), ?_⟩
    refine (congr($(K.liftCycles_i l (n + 1) (by simp) hl) (1 : Γ(X, V)))).trans ?_
    exact one_smul _ x
  have hlift : ∀ z : K.cycles n, ∃ a : Γ(F.cycles n, V),
      (F.iCycles n).app V a = m.f n (K.iCycles n z) := by
    intro z
    refine exists_cycle (m := n + 1) rfl _ ?_
    refine (congr($(m.comm n (n + 1)) (K.iCycles n z))).trans ?_
    refine (congrArg (m.f (n + 1)) congr($(K.iCycles_d n (n + 1)) z)).trans ?_
    exact map_zero (m.f (n + 1)).hom
  let u := tilde.adjunction.homEquiv _ _ (wh hV m n)
  have hu : ∀ c : K.homology n, u c = (wh hV m n).app ⊤ (tilde.toOpen _ ⊤ c) := fun c =>
    congr($(tilde.adjunction.homEquiv_unit (f := wh hV m n)) c)
  have hub : Function.Bijective u := by
    constructor
    · refine (injective_iff_map_eq_zero u.hom).2 fun c hc => ?_
      obtain ⟨z, rfl⟩ := hsπ c
      obtain ⟨a, ha⟩ := hlift z
      have h1 : pull k hV.fromSpec_preimage_self.ge _ ((F.homologyπ n).app V a) = 0 :=
        (hh n z a ha).symm.trans ((hu _).symm.trans hc)
      have h2 : (F.homologyπ n).app V a = 0 :=
        (chart_bijective hV _).1 (h1.trans (map_zero _).symm)
      have h3 : (F.pOpcycles n).app V (m.f n (K.iCycles n z)) = 0 := by
        have h4 := congr($(congrArg (fun c => Scheme.Modules.Hom.app c V) (F.homology_π_ι n)) a)
        rw [← ha]
        exact h4.symm.trans ((congrArg ((F.homologyι n).app V) h2).trans (map_zero _))
      obtain ⟨y, hy⟩ := hinj n (K.iCycles n z) congr($(K.iCycles_d n (n + 1)) z) h3
      have h4 : z = K.toCycles (n - 1) n y := by
        apply (ModuleCat.mono_iff_injective (K.iCycles n)).1 inferInstance
        exact hy.symm.trans (congr($(K.toCycles_i (n - 1) n) y)).symm
      rw [h4]
      exact congr($(K.toCycles_comp_homologyπ (n - 1) n) y)
    · intro t
      obtain ⟨s, rfl⟩ := (chart_bijective hV _).2 t
      obtain ⟨x, a, hx, ha, rfl⟩ := hsurj n s
      obtain ⟨z, rfl⟩ := hcyc x hx
      exact ⟨K.homologyπ n z, (hu _).trans (hh n z a ha)⟩
  have hui : IsIso u := (ConcreteCategory.isIso_iff_bijective u).2 hub
  have hq : IsIso (tilde.adjunction.counit.app
      ((Scheme.Modules.pullback hV.fromSpec).obj (F.homology n))) := by
    refine isIso_fromTildeΓ_iff.2 ?_
    exact (tilde.functor _).essImage.prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).app (F.homology n))
      ((isQuasicoherent_iff (F.homology n)).1 (hF n) V hV)
  have hw : IsIso (wh hV m n) := by
    have h1 : wh hV m n = (tilde.functor _).map u ≫ tilde.adjunction.counit.app _ :=
      (Equiv.symm_apply_apply (tilde.adjunction.homEquiv _ _) (wh hV m n)).symm.trans
        (tilde.adjunction.homEquiv_counit (g := u))
    rw [h1]
    infer_instance
  have h1 : homologyMap (theta hV m) n = ((K.sc n).mapHomologyIso (tilde.functor _)).hom ≫
      wh hV m n ≫ ((F.sc n).mapHomologyIso (Scheme.Modules.pullback hV.fromSpec)).inv := by
    rw [wh, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  rw [h1]
  exact inferInstance

end ModelCriterion

/-- For a K-injective `I` of injectives with `QCoh I`, the sections over `V` are a model of `I`. -/
theorem isModel_id {V : X.Opens} (hV : IsAffineOpen V) (I : CochainComplex X.Modules ℤ)
    [I.IsKInjective] [∀ n, Injective (I.X n)] (hI : QCoh I) :
    IsModel hV (𝟙 ((secMC V).obj I)) := by
  refine isModel_of_homology hV _ hI (fun n x _ hx' => ?_) (fun n s => ?_)
  · exact exists_d_eq hI hV (by ring) x hx'
  · obtain ⟨a, ha⟩ := exists_lift_section hI hV n s
    refine ⟨(I.iCycles n).app V a, a, ?_, rfl, ha⟩
    exact congr($(congrArg (fun c => Scheme.Modules.Hom.app c V) (I.iCycles_d n (n + 1))) a)

end LocalCriteria

end

end MathlibExt.AlgebraicGeometry.FourierMukai.Internal
