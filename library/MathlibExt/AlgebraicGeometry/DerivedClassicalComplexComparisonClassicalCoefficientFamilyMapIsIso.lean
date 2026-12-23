/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import MathlibExt.Algebra.Homology.DerivedCategory.Opposite
import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonClassicalCoefficientFamilyUnit
import MathlibExt.AlgebraicGeometry.SmallEtaleDerivedPullbackStalks

/-!
# The classical coefficient family map is an isomorphism

Let `f : A ⟶ B` be a map of ordinary algebras and `E` a vertex of the underived moduli space
over `A`. The coefficient family map goes from the derived inverse image of the étale complex of
`E` to the étale complex of the image of `E` over `B`. It is the counit of the derived inverse
image followed by the normalized étale coefficient map. We prove that it is an isomorphism, by
showing that both maps are.

* The counit is an isomorphism on bounded above complexes of étale modules whose stalks are
  projective, by `MathlibExt.AlgebraicGeometry.SmallEtaleDerivedPullbackStalks`.
* The étale module associated with an `A`-module `M` is universal among the étale modules with a
  map from `M` to their global sections. So its stalks are projective when `M` is, and the étale
  coefficient map is an isomorphism as soon as the ordinary one is.
* A complex of ordinary modules gives a right DG module over the coefficients of the constant
  algebra. Testing against these DG modules shows that the ordinary coefficient map is an
  isomorphism and that the ordinary complex of `E` is K-projective. This complex is exact in high
  degrees because `E` is perfect, so it is homotopy equivalent to a bounded above complex of
  projective modules.

The definitions and their references are in
`MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe w v₁ v₂ u₁ u₂ u

attribute [local instance] HasDerivedCategory.standard

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SmallEtaleDerivedPullback
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.DGSource
open scoped Simplicial

/-! ### Global sections of inverse images of tilde sheaves -/

section GlobalSections

namespace GlobalPullback

variable {X Y Z : Scheme.{u}}

private lemma unit_apply (f : X ⟶ Y) (M : Y.Modules) (x : Γ(M, ⊤)) :
    globalPullbackUnit f M x =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app ⊤ x := rfl

private lemma app_top_congr {M N : X.Modules} {f g : M ⟶ N} (h : f = g) (x : Γ(M, ⊤)) :
    f.app ⊤ x = g.app ⊤ x := by rw [h]

private lemma naturality (f : X ⟶ Y) {M N : Y.Modules} (g : M ⟶ N) (x : Γ(M, ⊤)) :
    ((Scheme.Modules.pullback f).map g).app ⊤ (globalPullbackUnit f M x) =
      globalPullbackUnit f N (g.app ⊤ x) :=
  (app_top_congr ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality g) x).symm

private lemma comp (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) (x : Γ(M, ⊤)) :
    ((Scheme.Modules.pullbackComp f g).hom.app M).app ⊤
      (globalPullbackUnit f _ (globalPullbackUnit g M x)) = globalPullbackUnit (f ≫ g) M x := by
  have h := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  have h' : globalPullbackUnit f _ (globalPullbackUnit g M x) =
      ((Scheme.Modules.pullbackComp f g).inv.app M).app ⊤ (globalPullbackUnit (f ≫ g) M x) :=
    app_top_congr h x
  rw [h']
  exact app_top_congr ((Scheme.Modules.pullbackComp f g).inv_hom_id_app M)
    (globalPullbackUnit (f ≫ g) M x)

private lemma congr {f g : X ⟶ Y} (h : f = g) (M : Y.Modules) (x : Γ(M, ⊤)) :
    ((Scheme.Modules.pullbackCongr h).hom.app M).app ⊤ (globalPullbackUnit f M x) =
      globalPullbackUnit g M x := by
  subst h
  rfl

private lemma paste {W P : Scheme.{u}} (b : P ⟶ W) (v : W ⟶ Y) (c : P ⟶ X) (g : X ⟶ Y)
    (w : b ≫ v = c ≫ g) (N : Y.Modules) (y : Γ(N, ⊤)) :
    ((Scheme.Modules.pullbackComp b v ≪≫ Scheme.Modules.pullbackCongr w ≪≫
      (Scheme.Modules.pullbackComp c g).symm).hom.app N).app ⊤
        (globalPullbackUnit b _ (globalPullbackUnit v N y)) =
      globalPullbackUnit c _ (globalPullbackUnit g N y) := by
  have h₃ : ((Scheme.Modules.pullbackComp c g).inv.app N).app ⊤
      (globalPullbackUnit (c ≫ g) N y) = globalPullbackUnit c _ (globalPullbackUnit g N y) := by
    rw [← comp c g N y]
    exact app_top_congr ((Scheme.Modules.pullbackComp c g).hom_inv_id_app N) _
  refine Eq.trans ?_ h₃
  refine congrArg (((Scheme.Modules.pullbackComp c g).inv.app N).app ⊤) ?_
  refine Eq.trans ?_ (congr w N y)
  exact congrArg (((Scheme.Modules.pullbackCongr w).hom.app N).app ⊤) (comp b v N y)

private lemma comp₃_apply {W X Y Z : AddCommGrpCat.{u}} (p : W ⟶ X) (q : X ⟶ Y) (r : Y ⟶ Z)
    (w : W) (y : Y) (h : q (p w) = y) : (p ≫ q ≫ r) w = r y := by
  subst h
  rfl

private lemma paste_comp (g : X ⟶ Y) (U : Y.Etale) (_ : HasPullback U.hom g)
    (w : pullback.fst U.hom g ≫ U.hom = pullback.snd U.hom g ≫ g)
    (M : Y.Modules) (y : Γ(M, ⊤)) {T : AddCommGrpCat.{u}}
    (r : Γ((Scheme.Modules.pullback g ⋙
      Scheme.Modules.pullback (pullback.snd U.hom g)).obj M, ⊤) ⟶ T) :
    (let b := pullback.fst U.hom g
      let c := pullback.snd U.hom g
      let N := (Scheme.Modules.pullback U.hom).obj M
      let comparison := Scheme.Modules.pullbackComp b U.hom ≪≫
        Scheme.Modules.pullbackCongr w ≪≫ (Scheme.Modules.pullbackComp c g).symm
      globalPullbackUnit b N ≫ (comparison.hom.app M).app ⊤ ≫ r) (globalPullbackUnit U.hom M y) =
        r (globalPullbackUnit (pullback.snd U.hom g) _ (globalPullbackUnit g M y)) :=
  comp₃_apply _ _ r _ _ (paste (pullback.fst U.hom g) U.hom (pullback.snd U.hom g) g w M y)

end GlobalPullback

section

variable (A : CommRingCat.{u}) (M : ModuleCat.{u} A)

/-- The section of the pulled back tilde sheaf attached to an element of the module. -/
private def tildeSection (U : (Spec A).Etale) (m : M) :
    Γ((Scheme.Modules.pullback U.hom).obj ((tilde.functor A).obj M), ⊤) :=
  globalPullbackUnit U.hom ((tilde.functor A).obj M) ((tilde.isoTop M).hom.hom m)

private lemma zarEtaleRestriction_tildeSection {U V : (Spec A).Etale} (a : U ⟶ V) (m : M) :
    zarEtaleRestriction A M a (tildeSection A M V m) = tildeSection A M U m := by
  have h₁ := GlobalPullback.comp a.left V.hom ((tilde.functor A).obj M) ((tilde.isoTop M).hom.hom m)
  have h₂ := GlobalPullback.congr (show a.left ≫ V.hom = U.hom from by cat_disch)
    ((tilde.functor A).obj M) ((tilde.isoTop M).hom.hom m)
  rw [← h₁] at h₂
  exact h₂

variable {A M}

private lemma tildeCoefficientMapAtTest_globalPullbackUnit {A B : CommRingCat.{u}} {f : A ⟶ B}
    {K : CochainComplex (ModuleCat.{u} A) ℤ} {K' : CochainComplex (ModuleCat.{u} B) ℤ}
    (a : ((Scheme.Modules.pullback (Spec.map f)).mapHomologicalComplex (.up ℤ)).obj
      (((tilde.functor A).mapHomologicalComplex (.up ℤ)).obj K) ⟶
        ((tilde.functor B).mapHomologicalComplex (.up ℤ)).obj K') (n : ℤ) (U : (Spec A).Etale)
    (y : Γ((tilde.functor A).obj (K.X n), ⊤)) :
    tildeCoefficientMapAtTest a n U (globalPullbackUnit U.hom ((tilde.functor A).obj (K.X n)) y) =
      globalPullbackUnit ((etaleBaseChange (Spec.map f)).obj U).hom ((tilde.functor B).obj (K'.X n))
        ((a.f n).app ⊤ (globalPullbackUnit (Spec.map f) ((tilde.functor A).obj (K.X n)) y)) := by
  unfold tildeCoefficientMapAtTest
  refine (GlobalPullback.paste_comp (Spec.map f) U _ _ ((tilde.functor A).obj (K.X n)) y _).trans ?_
  exact GlobalPullback.naturality _ (a.f n) _

private lemma tildeCoefficientMapAtTest_tildeSection {A B : CommRingCat.{u}} {f : A ⟶ B}
    (T : TildeAffinePullbackSource f)
    {K : CochainComplex (ModuleCat.{u} A) ℤ} {K' : CochainComplex (ModuleCat.{u} B) ℤ}
    (a : ((ModuleCat.extendScalars f.hom).mapHomologicalComplex (.up ℤ)).obj K ⟶ K') (n : ℤ)
    (U : (Spec A).Etale) (m : K.X n) :
    tildeCoefficientMapAtTest (tildeCoefficientMap T a) n U (tildeSection A (K.X n) U m) =
      tildeSection B (K'.X n) ((etaleBaseChange (Spec.map f)).obj U)
        ((a.f n).hom ((ModuleCat.ExtendRestrictScalarsAdj.Unit.map f.hom).hom m)) := by
  refine (tildeCoefficientMapAtTest_globalPullbackUnit (tildeCoefficientMap T a) n U _).trans ?_
  refine congrArg (globalPullbackUnit ((etaleBaseChange (Spec.map f)).obj U).hom
    ((tilde.functor B).obj (K'.X n))) ?_
  rw [tilde_coefficient_component]
  exact (congrArg _ (tilde_unit_top A B f T (K.X n) m)).trans (tilde_map_top B _ _ (a.f n) _)

end

end GlobalSections

/-! ### Presheaves of modules extended from a module over a base ring -/

section ConstantExtension

open TensorProduct
open scoped ChangeOfRings
open ModuleCat

namespace ModuleCat.ExtendScalars

variable {A S : Type u} [CommRing A] [CommRing S] (f : A →+* S) {M : ModuleCat.{u} A}
  {E : ModuleCat.{u} S}

/-- The linear map out of an extension of scalars given by a semilinear map. -/
private def lift (φ : M →+ E) (h : ∀ (r : A) (m : M), φ (r • m) = f r • φ m) :
    (extendScalars f).obj M ⟶ E :=
  ((extendRestrictScalarsAdj f).homEquiv M E).symm
    (ModuleCat.ofHom (Y := (restrictScalars f).obj E) { φ with map_smul' := h })

private lemma lift_one_tmul (φ : M →+ E) (h : ∀ (r : A) (m : M), φ (r • m) = f r • φ m) (m : M) :
    (lift f φ h).hom ((1 : S) ⊗ₜ[A, f] m) = φ m := by
  have h₁ := ((extendRestrictScalarsAdj f).homEquiv M E).apply_symm_apply
    (ModuleCat.ofHom (Y := (restrictScalars f).obj E) { φ with map_smul' := h })
  exact congr($h₁ m)

/-- The element `1 ⊗ m` of an extension of scalars. -/
private def one (M : ModuleCat.{u} A) : M →+ (extendScalars f).obj M where
  toFun m := (1 : S) ⊗ₜ[A, f] m
  map_zero' := TensorProduct.tmul_zero _ _
  map_add' := TensorProduct.tmul_add _

private lemma one_smul (r : A) (m : M) : one f M (r • m) = f r • one f M m :=
  (ExtendRestrictScalarsAdj.Unit.map f).hom.map_smul r m

private lemma lift_one (φ : M →+ E) (h : ∀ (r : A) (m : M), φ (r • m) = f r • φ m) (m : M) :
    (lift f φ h).hom (one f M m) = φ m :=
  lift_one_tmul f φ h m

private lemma hom_ext_one {g g' : (extendScalars f).obj M ⟶ E}
    (h : ∀ m, g.hom (one f M m) = g'.hom (one f M m)) : g = g' :=
  ExtendScalars.hom_ext h

private lemma induction_one {P : (extendScalars f).obj M → Prop} (x : (extendScalars f).obj M)
    (h₁ : ∀ (s : S) (m : M), P (s • one f M m)) (h₂ : ∀ x y, P x → P y → P (x + y)) :
    P x := by
  refine TensorProduct.inductionOn x (fun s m => ?_) (fun x y => h₂ x y)
  have h := h₁ (show S from s) m
  have h' : (show S from s) • one f M m = s ⊗ₜ[A] m :=
    (ExtendScalars.smul_tmul f (show S from s) (1 : S) m).trans
      (congrArg (fun t : S => t ⊗ₜ[A, f] m) (mul_one _))
  exact h' ▸ h

end ModuleCat.ExtendScalars

namespace PresheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}} {A : CommRingCat.{u}}
  (a : ∀ U : Cᵒᵖ, A ⟶ R.obj U) (ha : ∀ {U V : Cᵒᵖ} (i : U ⟶ V), a U ≫ R.map i = a V)

/-- The transition maps of `extendConst`. -/
private def extendConstMap (M : ModuleCat.{u} A) {U V : Cᵒᵖ} (i : U ⟶ V) :
    (extendScalars (a U).hom).obj M ⟶
      (ModuleCat.restrictScalars (R.map i).hom).obj ((extendScalars (a V).hom).obj M) :=
  ExtendScalars.lift (a U).hom
    (E := (ModuleCat.restrictScalars (R.map i).hom).obj ((extendScalars (a V).hom).obj M))
    (ExtendScalars.one (a V).hom M) (fun r m => by
      have h₁ : (R.map i).hom ((a U).hom r) = (a V).hom r := congr($(ha i) r)
      refine (ExtendScalars.one_smul _ r m).trans ?_
      rw [← h₁]
      rfl)

private lemma extendConstMap_one (M : ModuleCat.{u} A) {U V : Cᵒᵖ} (i : U ⟶ V) (m : M) :
    (extendConstMap a ha M i).hom (ExtendScalars.one (a U).hom M m) =
      ExtendScalars.one (a V).hom M m :=
  ExtendScalars.lift_one _ _ _ m

private lemma extendConstMap_comp (M : ModuleCat.{u} A) {U V W : Cᵒᵖ} (i : U ⟶ V) (j : V ⟶ W)
    (x : (extendScalars (a U).hom).obj M) :
    (extendConstMap a ha M (i ≫ j)).hom x =
      (extendConstMap a ha M j).hom ((extendConstMap a ha M i).hom x) := by
  induction x using ExtendScalars.induction_one with
  | h₁ s m =>
    have h₁ := (extendConstMap a ha M (i ≫ j)).hom.map_smul s (ExtendScalars.one (a U).hom M m)
    have h₂ := (extendConstMap a ha M i).hom.map_smul s (ExtendScalars.one (a U).hom M m)
    have h₃ := (extendConstMap a ha M j).hom.map_smul ((R.map i).hom s)
      (ExtendScalars.one (a V).hom M m)
    rw [extendConstMap_one] at h₁ h₂ h₃
    refine h₁.trans (Eq.trans ?_ ((congrArg _ h₂).trans h₃).symm)
    change (R.map (i ≫ j)).hom s • ExtendScalars.one (a W).hom M m =
      (R.map j).hom ((R.map i).hom s) • ExtendScalars.one (a W).hom M m
    rw [R.map_comp]
    rfl
  | h₂ x y hx hy =>
    refine ((extendConstMap a ha M (i ≫ j)).hom.map_add x y).trans ?_
    refine (congrArg₂ (· + ·) hx hy).trans ?_
    refine Eq.trans ?_ (congrArg (extendConstMap a ha M j).hom
      ((extendConstMap a ha M i).hom.map_add x y)).symm
    exact ((extendConstMap a ha M j).hom.map_add _ _).symm

/-- The presheaf of modules `U ↦ R(U) ⊗_A M`. -/
private def extendConst (M : ModuleCat.{u} A) :
    PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) where
  obj U := (extendScalars (a U).hom).obj M
  map {U V} i := extendConstMap a ha M i
  map_id U := by
    refine ExtendScalars.hom_ext_one _ fun m => ?_
    exact extendConstMap_one a ha M _ m
  map_comp {U V W} i j := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact extendConstMap_comp a ha M i j x

variable {M : ModuleCat.{u} A} {N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)}

/-- The morphism out of `extendConst` given by a compatible family of semilinear maps. -/
private def extendConstDesc (φ : ∀ U : Cᵒᵖ, M →+ N.obj U)
    (hφ : ∀ (U : Cᵒᵖ) (r : A) (m : M), φ U (r • m) = (show R.obj U from (a U).hom r) • φ U m)
    (hφ' : ∀ {U V : Cᵒᵖ} (i : U ⟶ V) (m : M), N.map i (φ U m) = φ V m) :
    extendConst a ha M ⟶ N where
  app U := ExtendScalars.lift (a U).hom (φ U) (hφ U)
  naturality {U V} i := by
    refine ExtendScalars.hom_ext_one _ fun m => ?_
    have h₁ : (extendConstMap a ha M i).hom (ExtendScalars.one (a U).hom M m) =
      ExtendScalars.one (a V).hom M m := extendConstMap_one a ha M i m
    have h₂ := ExtendScalars.lift_one (a U).hom (φ U) (hφ U) m
    have h₃ := ExtendScalars.lift_one (a V).hom (φ V) (hφ V) m
    refine Eq.trans ((congrArg (ExtendScalars.lift (a V).hom (φ V) (hφ V)).hom h₁).trans h₃) ?_
    exact (hφ' i m).symm.trans (congrArg (N.map i) h₂.symm)

private lemma extendConstDesc_app_one (φ : ∀ U : Cᵒᵖ, M →+ N.obj U)
    (hφ : ∀ (U : Cᵒᵖ) (r : A) (m : M), φ U (r • m) = (show R.obj U from (a U).hom r) • φ U m)
    (hφ' : ∀ {U V : Cᵒᵖ} (i : U ⟶ V) (m : M), N.map i (φ U m) = φ V m) (U : Cᵒᵖ) (m : M) :
    (extendConstDesc a ha φ hφ hφ').app U (ExtendScalars.one (a U).hom M m) = φ U m :=
  ExtendScalars.lift_one (a U).hom (φ U) (hφ U) m

private lemma extendConst_hom_ext {g g' : extendConst a ha M ⟶ N}
    (h : ∀ (U : Cᵒᵖ) (m : M), g.app U (ExtendScalars.one (a U).hom M m) =
      g'.app U (ExtendScalars.one (a U).hom M m)) : g = g' :=
  PresheafOfModules.hom_ext fun U => ExtendScalars.hom_ext_one _ fun m => h U m

variable {D : Type*} [Category* D] (G : D ⥤ C) (K : GrothendieckTopology C)

private lemma isLocallySurjective_of_isCoverDense [G.IsCoverDense K]
    {P F : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)} (θ : P ⟶ F)
    (h : ∀ W : D, Function.Surjective (θ.app (op (G.obj W)))) : IsLocallySurjective K θ where
  imageSieve_mem {U} s := by
    refine K.superset_covering ?_ (G.is_cover_of_isCoverDense K U)
    rintro V f ⟨⟨W, f₁, f₂, rfl⟩⟩
    refine Sieve.downward_closed _ ?_ f₁
    exact h W (F.map f₂.op s)

private lemma isLocallyInjective_of_isCoverDense [G.IsCoverDense K]
    {P F : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)} (θ : P ⟶ F)
    (h : ∀ W : D, Function.Injective (θ.app (op (G.obj W)))) : IsLocallyInjective K θ where
  equalizerSieve_mem {U} x y hxy := by
    refine K.superset_covering ?_ (G.is_cover_of_isCoverDense K U.unop)
    rintro V f ⟨⟨W, f₁, f₂, rfl⟩⟩
    refine Sieve.downward_closed _ ?_ f₁
    refine h W ?_
    exact (naturality_apply θ f₂.op x).trans ((congrArg (F.map f₂.op) hxy).trans
      (naturality_apply θ f₂.op y).symm)

/-- A presheaf of modules which is `R(U) ⊗_A M` on a dense family of objects has the universal
property of `M` with respect to sheaves. -/
private theorem existsUnique_hom_of_isCoverDense [G.IsCoverDense K]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {F : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)}
    (η : ∀ U : Cᵒᵖ, M →+ F.obj U)
    (hη : ∀ (U : Cᵒᵖ) (r : A) (m : M), η U (r • m) = (show R.obj U from (a U).hom r) • η U m)
    (hη' : ∀ {U V : Cᵒᵖ} (i : U ⟶ V) (m : M), F.map i (η U m) = η V m)
    (h : ∀ W : D, Function.Bijective ((extendConstDesc a ha η hη hη').app (op (G.obj W))))
    (hN : Presheaf.IsSheaf K N.presheaf) (φ : ∀ U : Cᵒᵖ, M →+ N.obj U)
    (hφ : ∀ (U : Cᵒᵖ) (r : A) (m : M), φ U (r • m) = (show R.obj U from (a U).hom r) • φ U m)
    (hφ' : ∀ {U V : Cᵒᵖ} (i : U ⟶ V) (m : M), N.map i (φ U m) = φ V m) :
    ∃! g : F ⟶ N, ∀ (U : Cᵒᵖ) (m : M), g.app U (η U m) = φ U m := by
  let θ := extendConstDesc a ha η hη hη'
  have := isLocallySurjective_of_isCoverDense G K θ fun W => (h W).2
  have := isLocallyInjective_of_isCoverDense G K θ fun W => (h W).1
  let e := homEquivOfIsLocallyBijective (f := θ) hN
  have key (g : F ⟶ N) : (∀ (U : Cᵒᵖ) (m : M), g.app U (η U m) = φ U m) ↔
      e g = extendConstDesc a ha φ hφ hφ' := by
    refine ⟨fun hg => extendConst_hom_ext a ha fun U m => ?_, fun hg U m => ?_⟩
    · rw [extendConstDesc_app_one]
      exact (congrArg (g.app U) (extendConstDesc_app_one a ha η hη hη' U m)).trans (hg U m)
    · have h₁ := congr($(hg).app U (ExtendScalars.one (a U).hom M m))
      rw [extendConstDesc_app_one] at h₁
      exact (congrArg (g.app U) (extendConstDesc_app_one a ha η hη hη' U m)).symm.trans h₁
  refine ⟨e.symm (extendConstDesc a ha φ hφ hφ'), (key _).2 (e.apply_symm_apply _), fun g hg => ?_⟩
  rw [Equiv.eq_symm_apply]
  exact (key g).1 hg

end PresheafOfModules

end ConstantExtension

/-! ### Sections of tilde sheaves over affine tests -/

section TildeSections

open ModuleCat

namespace GlobalPullback

variable {X Y : Scheme.{u}}

private lemma smul (f : X ⟶ Y) (M : Y.Modules) (r : Γ(Y, ⊤)) (x : Γ(M, ⊤)) :
    globalPullbackUnit f M (r • x) =
      (show Γ(X, ⊤) from f.appTop.hom r) • globalPullbackUnit f M x :=
  Scheme.Modules.Hom.app_smul ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) r x

end GlobalPullback

section

variable {A : CommRingCat.{u}}

/-- The ring map from the base ring to the global sections. -/
private def sectionRingHom {X : Scheme.{u}} (v : X ⟶ Spec A) : A ⟶ Γ(X, ⊤) :=
  (Scheme.ΓSpecIso A).inv ≫ v.appTop

private lemma sectionRingHom_comp {X Y : Scheme.{u}} (w : Y ⟶ X) (v : X ⟶ Spec A) :
    sectionRingHom v ≫ w.appTop = sectionRingHom (w ≫ v) := by
  simp [sectionRingHom]

private lemma isoTop_smul (M : ModuleCat.{u} A) (r : A) (m : M) :
    (tilde.isoTop M).hom.hom (r • m) =
      (show Γ(Spec A, ⊤) from (Scheme.ΓSpecIso A).inv r) •
        (show Γ((tilde.functor A).obj M, ⊤) from (tilde.isoTop M).hom.hom m) :=
  (tilde.isoTop M).hom.hom.map_smul r m

/-- The global sections of a pulled back tilde sheaf as a module over the global sections. -/
private def tildeSections {X : Scheme.{u}} (v : X ⟶ Spec A) (M : ModuleCat.{u} A) :
    ModuleCat.{u} Γ(X, ⊤) :=
  (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).obj
    ((Scheme.Modules.pullback v).obj ((tilde.functor A).obj M))

/-- The sections attached to the elements of the module. -/
private def tildeUnit {X : Scheme.{u}} (v : X ⟶ Spec A) (M : ModuleCat.{u} A) :
    M →+ tildeSections v M where
  toFun m := globalPullbackUnit v ((tilde.functor A).obj M) ((tilde.isoTop M).hom.hom m)
  map_zero' := by
    rw [map_zero]
    exact map_zero (globalPullbackUnit v ((tilde.functor A).obj M)).hom
  map_add' x y := by
    rw [map_add]
    exact map_add (globalPullbackUnit v ((tilde.functor A).obj M)).hom _ _

private lemma tildeUnit_smul {X : Scheme.{u}} (v : X ⟶ Spec A) (M : ModuleCat.{u} A) (r : A)
    (m : M) :
    tildeUnit v M (r • m) = (sectionRingHom v).hom r • tildeUnit v M m := by
  refine (congrArg (globalPullbackUnit v ((tilde.functor A).obj M)) (isoTop_smul M r m)).trans ?_
  exact GlobalPullback.smul v _ _ _

/-- The linear map from the extension of scalars to the global sections. -/
private def tildeLift {X : Scheme.{u}} (v : X ⟶ Spec A) (M : ModuleCat.{u} A) :
    (extendScalars (sectionRingHom v).hom).obj M ⟶ tildeSections v M :=
  ExtendScalars.lift (sectionRingHom v).hom (tildeUnit v M) (tildeUnit_smul v M)

private lemma tildeLift_one {X : Scheme.{u}} (v : X ⟶ Spec A) (M : ModuleCat.{u} A) (m : M) :
    (tildeLift v M).hom (ExtendScalars.one (sectionRingHom v).hom M m) = tildeUnit v M m :=
  ExtendScalars.lift_one _ _ _ m

private lemma tildeLift_bijective_aux₁ {B : CommRingCat.{u}} (b : A ⟶ B) (r : A) :
    (sectionRingHom (Spec.map b)).hom r = (Scheme.ΓSpecIso B).inv.hom (b.hom r) :=
  congr($((Scheme.ΓSpecIso_inv_naturality b).symm) r)

/-- The comparison of the global sections with the extension of scalars. -/
private def tildeSectionsMap {B : CommRingCat.{u}} (b : A ⟶ B) (T : TildeAffinePullbackSource b)
    (M : ModuleCat.{u} A) : tildeSections (Spec.map b) M →+ (extendScalars b.hom).obj M where
  toFun x := (tilde.isoTop ((extendScalars b.hom).obj M)).inv.hom
    ((T.iso.hom.app M).app ⊤ (show Γ((Scheme.Modules.pullback (Spec.map b)).obj
      ((tilde.functor A).obj M), ⊤) from x))
  map_zero' := (congrArg (tilde.isoTop ((extendScalars b.hom).obj M)).inv.hom
    (map_zero ((T.iso.hom.app M).app ⊤).hom)).trans (map_zero _)
  map_add' _ _ := (congrArg (tilde.isoTop ((extendScalars b.hom).obj M)).inv.hom
    (map_add ((T.iso.hom.app M).app ⊤).hom _ _)).trans (map_add _ _ _)

private lemma tildeSectionsMap_bijective {B : CommRingCat.{u}} (b : A ⟶ B)
    (T : TildeAffinePullbackSource b) (M : ModuleCat.{u} A) :
    Function.Bijective (tildeSectionsMap b T M) := by
  have h₁ : Function.Bijective (tilde.isoTop ((extendScalars b.hom).obj M)).inv.hom :=
    ConcreteCategory.bijective_of_isIso (tilde.isoTop ((extendScalars b.hom).obj M)).inv
  have h₂ : Function.Bijective ((T.iso.hom.app M).app ⊤).hom :=
    ConcreteCategory.bijective_of_isIso ((T.iso.hom.app M).app ⊤)
  exact h₁.comp h₂

private lemma tildeSectionsMap_unit {B : CommRingCat.{u}} (b : A ⟶ B)
    (T : TildeAffinePullbackSource b) (M : ModuleCat.{u} A) (m : M) :
    tildeSectionsMap b T M (tildeUnit (Spec.map b) M m) = ExtendScalars.one b.hom M m :=
  T.unit_eq M m

private lemma tildeSectionsMap_smul {B : CommRingCat.{u}} (b : A ⟶ B)
    (T : TildeAffinePullbackSource b) (M : ModuleCat.{u} A) (t : B)
    (x : tildeSections (Spec.map b) M) :
    tildeSectionsMap b T M ((Scheme.ΓSpecIso B).inv.hom t • x) = t • tildeSectionsMap b T M x := by
  refine (congrArg (tilde.isoTop ((extendScalars b.hom).obj M)).inv.hom
    (Scheme.Modules.Hom.app_smul (T.iso.hom.app M) ((Scheme.ΓSpecIso B).inv.hom t) x)).trans ?_
  exact (tilde.isoTop ((extendScalars b.hom).obj M)).inv.hom.map_smul t _

/-- The global sections of the inverse image of a tilde sheaf along a map of affine schemes are the
extension of scalars. -/
private theorem tildeLift_bijective {B : CommRingCat.{u}} (b : A ⟶ B)
    (T : TildeAffinePullbackSource b) (M : ModuleCat.{u} A) :
    Function.Bijective (tildeLift (Spec.map b) M).hom := by
  let e := Scheme.ΓSpecIso B
  let P := (extendScalars (sectionRingHom (Spec.map b)).hom).obj M
  let Q := (extendScalars b.hom).obj M
  let lam (x : P) : Q := tildeSectionsMap b T M ((tildeLift (Spec.map b) M).hom x)
  have lam_add (x y : P) : lam (x + y) = lam x + lam y := by
    simp only [lam, map_add]
  have lam_one (m : M) : lam (ExtendScalars.one _ M m) = ExtendScalars.one b.hom M m := by
    simp only [lam]
    rw [tildeLift_one, tildeSectionsMap_unit]
  have lam_smul (t : B) (x : P) : lam (e.inv.hom t • x) = t • lam x := by
    simp only [lam]
    rw [map_smul]
    exact tildeSectionsMap_smul b T M t _
  let mu : Q ⟶ (restrictScalars e.inv.hom).obj P :=
    ExtendScalars.lift b.hom (E := (restrictScalars e.inv.hom).obj P)
      (ExtendScalars.one (sectionRingHom (Spec.map b)).hom M) (fun r m => by
        refine (ExtendScalars.one_smul _ r m).trans ?_
        rw [tildeLift_bijective_aux₁]
        rfl)
  have mu_one (m : M) : mu.hom (ExtendScalars.one b.hom M m) = ExtendScalars.one _ M m :=
    ExtendScalars.lift_one _ _ _ m
  have mu_smul (t : B) (x : Q) : mu.hom (t • x) = (e.inv.hom t • (show P from mu.hom x) : P) :=
    mu.hom.map_smul t x
  have he (s : Γ(Spec B, ⊤)) : e.inv.hom (e.hom.hom s) = s := congr($(e.hom_inv_id) s)
  have h₁ (x : P) : (show P from mu.hom (lam x)) = x := by
    induction x using ExtendScalars.induction_one with
    | h₁ s m =>
      rw [← he s, lam_smul, lam_one]
      exact (mu_smul _ _).trans (congrArg (fun y : P => e.inv.hom (e.hom.hom s) • y) (mu_one m))
    | h₂ x y hx hy =>
      rw [lam_add]
      exact (map_add mu.hom _ _).trans (congrArg₂ (· + ·) hx hy)
  have h₂ (y : Q) : lam (show P from mu.hom y) = y := by
    induction y using ExtendScalars.induction_one with
    | h₁ t m =>
      refine (congrArg lam (mu_smul t _)).trans ?_
      rw [lam_smul]
      exact congrArg (fun y : Q => t • y) ((congrArg lam (mu_one m)).trans (lam_one m))
    | h₂ x y hx hy =>
      refine (congrArg lam (map_add mu.hom x y)).trans ((lam_add _ _).trans ?_)
      exact congrArg₂ (· + ·) hx hy
  have h : Function.Bijective lam :=
    ⟨Function.LeftInverse.injective (g := fun y => mu.hom y) h₁,
      Function.RightInverse.surjective (g := fun y => mu.hom y) h₂⟩
  exact (Function.Bijective.of_comp_iff' (tildeSectionsMap_bijective b T M) _).1 h

end

end TildeSections

/-! ### The universal property of the associated étale module -/

section EtaleUniversal

open ModuleCat

section

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {A : CommRingCat.{u}}
  (J : AffineEtaleModuleSource O A) (M : ModuleCat.{u} A)

/-- The étale structure presheaf with values in commutative rings. -/
private abbrev etaleCommRing (X : Scheme.{u}) : X.Etaleᵒᵖ ⥤ CommRingCat.{u} :=
  (Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ

/-- The ring maps from the base ring to the étale structure presheaf. -/
private def etaleSectionRingHom (U : (Spec A).Etaleᵒᵖ) : A ⟶ (etaleCommRing (Spec A)).obj U :=
  sectionRingHom U.unop.hom

private lemma etaleSectionRingHom_map {U V : (Spec A).Etaleᵒᵖ} (i : U ⟶ V) :
    etaleSectionRingHom U ≫ (etaleCommRing (Spec A)).map i = etaleSectionRingHom V := by
  refine (sectionRingHom_comp i.unop.left U.unop.hom).trans ?_
  exact congrArg sectionRingHom (show i.unop.left ≫ U.unop.hom = V.unop.hom from by cat_disch)

/-- The sections of the associated étale module attached to the elements of the module. -/
private def etaleUnit (U : (Spec A).Etale) : M →+ (J.functor.obj M).val.obj (op U) where
  toFun m := ((J.testIso U).inv.app M).hom (tildeUnit U.hom M m)
  map_zero' := (congrArg ((J.testIso U).inv.app M).hom (map_zero (tildeUnit U.hom M))).trans
    (map_zero _)
  map_add' x y := (congrArg ((J.testIso U).inv.app M).hom (map_add (tildeUnit U.hom M) x y)).trans
    (map_add _ _ _)

private lemma testIso_etaleUnit (U : (Spec A).Etale) (m : M) :
    ((J.testIso U).hom.app M).hom (etaleUnit J M U m) = tildeUnit U.hom M m :=
  congr($((J.testIso U).inv_hom_id_app M) (tildeUnit U.hom M m))

private lemma testIso_bijective (U : (Spec A).Etale) :
    Function.Bijective ((J.testIso U).hom.app M).hom :=
  ConcreteCategory.bijective_of_isIso ((J.testIso U).hom.app M)

private lemma etaleUnit_smul (U : (Spec A).Etale) (r : A) (m : M) :
    etaleUnit J M U (r • m) = (show (etaleCommRing (Spec A)).obj (op U) from
      (etaleSectionRingHom (op U)).hom r) • etaleUnit J M U m :=
  (congrArg ((J.testIso U).inv.app M).hom (tildeUnit_smul U.hom M r m)).trans
    (((J.testIso U).inv.app M).hom.map_smul _ _)

private lemma etaleUnit_map {U V : (Spec A).Etale} (i : U ⟶ V) (m : M) :
    (J.functor.obj M).val.map i.op (etaleUnit J M V m) = etaleUnit J M U m := by
  refine (testIso_bijective J M U).1 ?_
  rw [testIso_etaleUnit]
  refine (congr($(J.testRestriction M i) (etaleUnit J M V m))).trans ?_
  refine (congrArg (zarEtaleRestriction A M i) (testIso_etaleUnit J M V m)).trans ?_
  exact zarEtaleRestriction_tildeSection A M i m

private lemma tildeLift_bijective'
    (T : ∀ {B : CommRingCat.{u}} (b : A ⟶ B), TildeAffinePullbackSource b)
    {B : CommRingCat.{u}} (v : Spec B ⟶ Spec A) : Function.Bijective (tildeLift v M).hom := by
  obtain ⟨b, rfl⟩ := Spec.map_surjective v
  exact tildeLift_bijective b (T b) M

/-- The linear map from the extension of scalars to the sections of the associated module. -/
private def etaleLift (U : (Spec A).Etale) :
    (extendScalars (etaleSectionRingHom (op U)).hom).obj M ⟶
      (show ModuleCat.{u} ((etaleCommRing (Spec A)).obj (op U)) from
        (J.functor.obj M).val.obj (op U)) :=
  ExtendScalars.lift (etaleSectionRingHom (op U)).hom
    (E := (show ModuleCat.{u} ((etaleCommRing (Spec A)).obj (op U)) from
      (J.functor.obj M).val.obj (op U))) (etaleUnit J M U) (etaleUnit_smul J M U)

private lemma etaleLift_one (U : (Spec A).Etale) (m : M) :
    (etaleLift J M U).hom (ExtendScalars.one (etaleSectionRingHom (op U)).hom M m) =
      etaleUnit J M U m :=
  ExtendScalars.lift_one (etaleSectionRingHom (op U)).hom
    (E := (show ModuleCat.{u} ((etaleCommRing (Spec A)).obj (op U)) from
      (J.functor.obj M).val.obj (op U))) (etaleUnit J M U) (etaleUnit_smul J M U) m

/-- The comparison with the global sections of the pulled back tilde sheaf. -/
private def etaleTestMap (U : (Spec A).Etale) :
    (show ModuleCat.{u} ((etaleCommRing (Spec A)).obj (op U)) from
      (J.functor.obj M).val.obj (op U)) ⟶ tildeSections U.hom M :=
  (J.testIso U).hom.app M

private lemma etaleLift_testIso (U : (Spec A).Etale) :
    etaleLift J M U ≫ etaleTestMap J M U = tildeLift U.hom M := by
  refine ExtendScalars.hom_ext_one _ fun m => ?_
  refine Eq.trans ?_ (tildeLift_one U.hom M m).symm
  exact (congrArg (etaleTestMap J M U).hom (etaleLift_one J M U m)).trans
    (testIso_etaleUnit J M U m)

private lemma etaleLift_bijective
    (T : ∀ {B : CommRingCat.{u}} (b : A ⟶ B), TildeAffinePullbackSource b)
    (W : (Spec A).AffineEtale) :
    Function.Bijective (etaleLift J M ((Scheme.AffineEtale.Spec (Spec A)).obj W)).hom := by
  let V := (Scheme.AffineEtale.Spec (Spec A)).obj W
  refine (Function.Bijective.of_comp_iff' (testIso_bijective J M V) _).1 ?_
  have h₁ : Function.Bijective (tildeLift V.hom M).hom :=
    tildeLift_bijective' M T (B := W.left.unop) W.hom
  rw [← etaleLift_testIso J M V] at h₁
  exact h₁

/-- The associated étale module of `M` is the universal étale module with compatible semilinear maps
from `M` to its sections. -/
private theorem existsUnique_hom_etale
    (T : ∀ {B : CommRingCat.{u}} (b : A ⟶ B), TildeAffinePullbackSource b)
    (N : EtaleModules O (Spec A)) (φ : ∀ U : (Spec A).Etaleᵒᵖ, M →+ N.val.obj U)
    (hφ : ∀ (U : (Spec A).Etaleᵒᵖ) (r : A) (m : M), φ U (r • m) =
      (show (etaleCommRing (Spec A)).obj U from (etaleSectionRingHom U).hom r) • φ U m)
    (hφ' : ∀ {U V : (Spec A).Etaleᵒᵖ} (i : U ⟶ V) (m : M), N.val.map i (φ U m) = φ V m) :
    ∃! g : J.functor.obj M ⟶ N, ∀ (U : (Spec A).Etaleᵒᵖ) (m : M),
      g.val.app U (etaleUnit J M U.unop m) = φ U m := by
  have h := PresheafOfModules.existsUnique_hom_of_isCoverDense
    (R := etaleCommRing (Spec A)) (M := M) (F := (J.functor.obj M).val) (N := N.val)
    etaleSectionRingHom etaleSectionRingHom_map
    (Scheme.AffineEtale.Spec (Spec A)) (Spec A).smallEtaleTopology
    (fun U => etaleUnit J M U.unop) (fun U r m => etaleUnit_smul J M U.unop r m)
    (fun i m => etaleUnit_map J M i.unop m) ?_ N.isSheaf φ hφ hφ'
  · obtain ⟨g, hg, hg'⟩ := h
    exact ⟨⟨g⟩, hg, fun g₂ hg₂ => SheafOfModules.hom_ext (hg' g₂.val hg₂)⟩
  · exact fun W => etaleLift_bijective J M T W

/-- The associated étale module of `M` is the universal étale module with a map from `M` to its
sections over a final object. -/
private theorem existsUnique_hom_etale_of_isTerminal
    (T : ∀ {B : CommRingCat.{u}} (b : A ⟶ B), TildeAffinePullbackSource b)
    {Y : (Spec A).Etale} (hY : IsTerminal Y) (N : EtaleModules O (Spec A))
    (φ : M →+ N.val.obj (op Y))
    (hφ : ∀ (r : A) (m : M), φ (r • m) = (show (etaleCommRing (Spec A)).obj (op Y) from
      (etaleSectionRingHom (op Y)).hom r) • φ m) :
    ∃! g : J.functor.obj M ⟶ N, ∀ (m : M), g.val.app (op Y) (etaleUnit J M Y m) = φ m := by
  let r (U : (Spec A).Etaleᵒᵖ) : op Y ⟶ U := (hY.from U.unop).op
  have hr {U V : (Spec A).Etaleᵒᵖ} (i : U ⟶ V) : r U ≫ i = r V :=
    Quiver.Hom.unop_inj (hY.hom_ext _ _)
  obtain ⟨g, hg, hg'⟩ := existsUnique_hom_etale J M T N
    (fun U => (N.val.presheaf.map (r U)).hom.comp φ) (fun U a m => by
      refine (congrArg (N.val.map (r U)) (hφ a m)).trans ((N.val.map_smul _ _ _).trans ?_)
      refine congrArg (fun t : (etaleCommRing (Spec A)).obj U =>
        t • (show N.val.obj U from N.val.map (r U) (φ m))) ?_
      exact congr($(etaleSectionRingHom_map (r U)) a)) (fun {U V} i m => by
      refine (N.val.map_comp_apply (r U) i (φ m)).symm.trans ?_
      rw [hr]
      rfl)
  refine ⟨g, fun m => ?_, fun g₂ hg₂ => hg' g₂ fun U m => ?_⟩
  · refine (hg (op Y) m).trans ?_
    have h : r (op Y) = 𝟙 _ := Quiver.Hom.unop_inj (hY.hom_ext _ _)
    exact (N.val.congr_map_apply h (φ m)).trans (by simp)
  · refine Eq.trans ?_ (congrArg (N.val.map (r U)) (hg₂ m))
    refine Eq.trans ?_ (PresheafOfModules.naturality_apply g₂.val (r U) _)
    exact congrArg (g₂.val.app U) (etaleUnit_map J M (r U).unop m).symm

end

end EtaleUniversal

/-! ### Projective stalks of the associated étale module -/

section EtaleProjective

open ModuleCat

section

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {A : CommRingCat.{u}}
  (J : AffineEtaleModuleSource O A) (M : ModuleCat.{u} A)

variable (O) in
/-- The sections over an étale test, as modules over the base ring. -/
private def etaleSections (Y : (Spec A).Etale) : EtaleModules O (Spec A) ⥤ ModuleCat.{u} A :=
  SheafOfModules.evaluation (etaleStructureRing O (Spec A)) (op Y) ⋙
    ModuleCat.restrictScalars (etaleSectionRingHom (op Y)).hom

private lemma etaleSections_map_apply (Y : (Spec A).Etale) {N N' : EtaleModules O (Spec A)}
    (g : N ⟶ N') (x : (etaleSections O Y).obj N) :
    ((etaleSections O Y).map g).hom x = g.val.app (op Y) x := rfl

/-- The map from the module to the sections of the associated étale module. -/
private def etaleSectionsUnit (Y : (Spec A).Etale) :
    M ⟶ (etaleSections O Y).obj (J.functor.obj M) :=
  ModuleCat.ofHom (Y := (etaleSections O Y).obj (J.functor.obj M))
    { etaleUnit J M Y with map_smul' := etaleUnit_smul J M Y }

/-- The universal property of the associated étale module. -/
private theorem etaleSectionsUnit_comp_bijective
    (T : ∀ {B : CommRingCat.{u}} (b : A ⟶ B), TildeAffinePullbackSource b)
    {Y : (Spec A).Etale} (hY : IsTerminal Y) (N : EtaleModules O (Spec A)) :
    Function.Bijective (fun g : J.functor.obj M ⟶ N =>
      etaleSectionsUnit J M Y ≫ (etaleSections O Y).map g) := by
  refine (Function.bijective_iff_existsUnique _).2 fun φ => ?_
  obtain ⟨g, hg, hg'⟩ := existsUnique_hom_etale_of_isTerminal J M T hY N φ.hom.toAddMonoidHom
    (fun r m => φ.hom.map_smul r m)
  refine ⟨g, ?_, fun g₂ hg₂ => hg' g₂ fun m => congr($hg₂ m)⟩
  exact ModuleCat.hom_ext (LinearMap.ext fun m => hg m)

/-- The étale module associated with a projective module has projective stalks. -/
private theorem hasProjectiveStalks_functor_obj
    (T : ∀ {B : CommRingCat.{u}} (b : A ⟶ B), TildeAffinePullbackSource b) [Projective M] :
    HasProjectiveStalks (J.functor.obj M) := by
  intro Ω _ _ s
  let Y : (Spec A).Etale := MorphismProperty.Over.mk ⊤ (𝟙 (Spec A)) inferInstance
  have hY : IsTerminal Y := MorphismProperty.Over.mkIdTerminal _ _
  let G := SheafOfModules.skyscraperModuleFunctor (Scheme.pointSmallEtale s)
    (R := etaleStructureRing O (Spec A))
  let adj := SheafOfModules.stalkSkyscraperAdjunction (Scheme.pointSmallEtale s)
    (R := etaleStructureRing O (Spec A))
  refine ⟨fun {E₁ E₂} f e he => ?_⟩
  have hs : Epi ((etaleSections O Y).map (G.map e)) := by
    rw [ModuleCat.epi_iff_surjective] at he ⊢
    intro ψ
    choose t ht using he
    exact ⟨fun v => t (ψ v), funext fun v => ht (ψ v)⟩
  let φ := etaleSectionsUnit J M Y ≫ (etaleSections O Y).map (adj.homEquiv _ _ f)
  obtain ⟨g, hg⟩ := (etaleSectionsUnit_comp_bijective J M T hY _).2
    (Projective.factorThru φ ((etaleSections O Y).map (G.map e)))
  dsimp only at hg
  refine ⟨(adj.homEquiv _ _).symm g, ?_⟩
  rw [← adj.homEquiv_naturality_right_symm, Equiv.symm_apply_eq]
  refine (etaleSectionsUnit_comp_bijective J M T hY _).1 ?_
  dsimp only
  rw [Functor.map_comp, ← Category.assoc, hg, Projective.factorThru_comp]

end

end EtaleProjective

/-! ### The étale coefficient map -/

section EtaleCoefficient

open ModuleCat

/-- The final étale test. -/
private def etaleTop (S : Scheme.{u}) : S.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 S) (inferInstanceAs (Etale (𝟙 S)))

private instance isIso_etaleTop_hom (S : Scheme.{u}) : IsIso (etaleTop S).hom :=
  inferInstanceAs (IsIso (𝟙 S))

/-- An étale test whose structure map is an isomorphism is final. -/
private def isTerminalOfIsIso {S : Scheme.{u}} (U : S.Etale) [IsIso U.hom] : IsTerminal U :=
  (MorphismProperty.Over.mkIdTerminal (@Etale) S).ofIso
    (MorphismProperty.Over.isoMk (asIso U.hom) (Category.comp_id U.hom)).symm

private instance isIso_etaleBaseChange_etaleTop_hom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsIso ((etaleBaseChange f).obj (etaleTop Y)).hom :=
  inferInstanceAs (IsIso (pullback.snd (𝟙 Y) f))

section

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {A B : CommRingCat.{u}} {f : A ⟶ B}

private lemma ringMap_etaleSectionRingHom (D : EtaleRingedMapSource O (Spec.map f))
    (Y : (Spec A).Etale) (r : A) :
    D.ringMap.hom.app (op Y) ((etaleSectionRingHom (op Y)).hom r) =
      (etaleSectionRingHom (op ((etaleBaseChange (Spec.map f)).obj Y))).hom (f.hom r) := by
  have h₁ : etaleSectionRingHom (op Y) ≫ (pullback.fst Y.hom (Spec.map f)).appTop =
      f ≫ etaleSectionRingHom (op ((etaleBaseChange (Spec.map f)).obj Y)) := by
    refine (sectionRingHom_comp (pullback.fst Y.hom (Spec.map f)) Y.hom).trans ?_
    refine (congrArg sectionRingHom (pullback.condition (f := Y.hom) (g := Spec.map f))).trans ?_
    refine (sectionRingHom_comp (pullback.snd Y.hom (Spec.map f)) (Spec.map f)).symm.trans ?_
    change ((Scheme.ΓSpecIso A).inv ≫ (Spec.map f).appTop) ≫ _ = f ≫ (Scheme.ΓSpecIso B).inv ≫ _
    rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
    rfl
  rw [D.ringMap_eq]
  exact congr($h₁ r)

/-- The sections of a direct image, as modules over the base ring. -/
private def etaleSectionsPushforward (D : EtaleRingedMapSource O (Spec.map f)) (Y : (Spec A).Etale)
    (N : EtaleModules O (Spec B)) :
    (etaleSections O Y).obj ((etaleModulePushforward D).obj N) ⟶
      (ModuleCat.restrictScalars f.hom).obj
        ((etaleSections O ((etaleBaseChange (Spec.map f)).obj Y)).obj N) :=
  ModuleCat.ofHom (X := (etaleSections O Y).obj ((etaleModulePushforward D).obj N))
    (Y := (ModuleCat.restrictScalars f.hom).obj
        ((etaleSections O ((etaleBaseChange (Spec.map f)).obj Y)).obj N))
    { toFun x := x
      map_add' _ _ := rfl
      map_smul' r x := congrArg (fun t : (etaleCommRing (Spec B)).obj
        (op ((etaleBaseChange (Spec.map f)).obj Y)) =>
          t • (show N.val.obj (op ((etaleBaseChange (Spec.map f)).obj Y)) from x))
            (ringMap_etaleSectionRingHom D Y r) }

variable {L : EtalePullbackSystem O} {J : AffineEtaleModuleSource O A}
  {J' : AffineEtaleModuleSource O B} {K : CochainComplex (ModuleCat.{u} A) ℤ}
  {K' : CochainComplex (ModuleCat.{u} B) ℤ} {T : TildeAffinePullbackSource f}
  {a : ((ModuleCat.extendScalars f.hom).mapHomologicalComplex (.up ℤ)).obj K ⟶ K'}

/-- The normalization of the coefficient map on the sections attached to the elements. -/
private lemma etaleCoefficientMate_unit
    (S : EtaleCoefficientMapSource L f J J' (tildeCoefficientMap T a)) (n : ℤ) (Y : (Spec A).Etale)
    (m : K.X n) :
    ((etaleCoefficientMate (L := L) f S.map).f n).val.app (op Y) (etaleUnit J (K.X n) Y m) =
      etaleUnit J' (K'.X n) ((etaleBaseChange (Spec.map f)).obj Y)
        ((a.f n).hom (ExtendScalars.one f.hom (K.X n) m)) := by
  have h₁ := S.normalized n Y (etaleUnit J (K.X n) Y m)
  have h₂ := testIso_etaleUnit J (K.X n) Y m
  have h₃ := tildeCoefficientMapAtTest_tildeSection T a n Y m
  have h₄ := testIso_etaleUnit J' (K'.X n) ((etaleBaseChange (Spec.map f)).obj Y)
    ((a.f n).hom (ExtendScalars.one f.hom (K.X n) m))
  have key {x y : (J'.functor.obj (K'.X n)).val.obj (op ((etaleBaseChange (Spec.map f)).obj Y))}
      (h : ((J'.testIso ((etaleBaseChange (Spec.map f)).obj Y)).hom.app (K'.X n)).hom x =
        ((J'.testIso ((etaleBaseChange (Spec.map f)).obj Y)).hom.app (K'.X n)).hom y) : x = y :=
    (testIso_bijective J' (K'.X n) _).1 h
  refine key ?_
  refine Eq.trans ?_ h₄.symm
  refine Eq.trans ?_ h₃
  refine h₁.trans ?_
  exact congrArg (tildeCoefficientMapAtTest (tildeCoefficientMap T a) n Y) h₂

/-- The map of modules induced on the sections by a morphism out of an inverse image. -/
private def mateSections {M : ModuleCat.{u} A} (D : EtaleRingedMapSource O (Spec.map f))
    (N : EtaleModules O (Spec B))
    (k : (etaleModulePullback D).obj (J.functor.obj M) ⟶ N) :
    M ⟶ (ModuleCat.restrictScalars f.hom).obj
      ((etaleSections O ((etaleBaseChange (Spec.map f)).obj (etaleTop (Spec A)))).obj N) :=
  etaleSectionsUnit J M (etaleTop (Spec A)) ≫
    (etaleSections O (etaleTop (Spec A))).map ((etalePullPushAdjunction D).homEquiv _ _ k) ≫
      etaleSectionsPushforward D (etaleTop (Spec A)) N

private lemma mateSections_injective {M : ModuleCat.{u} A} (D : EtaleRingedMapSource O (Spec.map f))
    (TA : ∀ {R : CommRingCat.{u}} (b : A ⟶ R), TildeAffinePullbackSource b)
    (N : EtaleModules O (Spec B)) :
    Function.Injective (mateSections (J := J) (M := M) D N) := by
  intro k₁ k₂ h
  refine ((etalePullPushAdjunction D).homEquiv _ _).injective ?_
  refine (etaleSectionsUnit_comp_bijective J M TA (isTerminalOfIsIso (etaleTop (Spec A))) _).1 ?_
  exact ModuleCat.hom_ext (LinearMap.ext fun m => congr($h m))

/-- The étale coefficient map is an isomorphism when the ordinary one is. -/
private theorem isIso_etaleCoefficientMap
    (TA : ∀ {R : CommRingCat.{u}} (b : A ⟶ R), TildeAffinePullbackSource b)
    (TB : ∀ {R : CommRingCat.{u}} (b : B ⟶ R), TildeAffinePullbackSource b)
    (S : EtaleCoefficientMapSource L f J J' (tildeCoefficientMap T a)) [IsIso a] : IsIso S.map := by
  have (n : ℤ) : IsIso (S.map.f n) := by
    let D := L.ringed (Spec.map f)
    let Y := etaleTop (Spec A)
    let Y' := (etaleBaseChange (Spec.map f)).obj Y
    have hY' : IsTerminal Y' := isTerminalOfIsIso Y'
    let g : (etaleModulePullback D).obj (J.functor.obj (K.X n)) ⟶ J'.functor.obj (K'.X n) :=
      S.map.f n
    have han : IsIso (a.f n) := inferInstance
    let F := ModuleCat.extendScalars f.hom
    let an : F.obj (K.X n) ⟶ K'.X n := a.f n
    -- the value of a composite on the sections attached to the elements
    have key (N : EtaleModules O (Spec B)) (h : J'.functor.obj (K'.X n) ⟶ N) (m : K.X n) :
        (mateSections D N (g ≫ h)).hom m =
          (an ≫ etaleSectionsUnit J' (K'.X n) Y' ≫ (etaleSections O Y').map h).hom
            (ExtendScalars.one f.hom (K.X n) m) := by
      have h₁ : (etalePullPushAdjunction D).homEquiv _ _ (g ≫ h) =
          (etaleCoefficientMate (L := L) f S.map).f n ≫ (etaleModulePushforward D).map h := by
        rw [Adjunction.homEquiv_naturality_right]
        exact congrArg (· ≫ (etaleModulePushforward D).map h)
          (etale_mate_component O L A B f _ _ S.map n).symm
      have h₂ : (mateSections D N (g ≫ h)).hom m =
          ((etalePullPushAdjunction D).homEquiv _ _ (g ≫ h)).val.app (op Y)
            (etaleUnit J (K.X n) Y m) := rfl
      rw [h₂, h₁]
      exact congrArg (h.val.app (op Y')) (etaleCoefficientMate_unit S n Y m)
    change IsIso g
    rw [isIso_iff_coyoneda_map_bijective]
    intro N
    refine ⟨fun h₁ h₂ heq => ?_, fun k => ?_⟩
    · refine (etaleSectionsUnit_comp_bijective J' _ TB hY' N).1 ((cancel_epi an).1 ?_)
      refine ExtendScalars.hom_ext_one _ fun m => ?_
      refine (key N h₁ m).symm.trans (Eq.trans ?_ (key N h₂ m))
      exact congrArg (fun t => (mateSections D N t).hom m) heq
    · let φ : F.obj (K.X n) ⟶ (etaleSections O Y').obj N :=
        ((extendRestrictScalarsAdj f.hom).homEquiv _ _).symm (mateSections D N k)
      have hφ (m : K.X n) :
          φ.hom (ExtendScalars.one f.hom (K.X n) m) = (mateSections D N k).hom m :=
        congr($(((extendRestrictScalarsAdj f.hom).homEquiv _ _).apply_symm_apply
          (mateSections D N k)) m)
      obtain ⟨h, hh⟩ := (etaleSectionsUnit_comp_bijective J' _ TB hY' N).2 (inv an ≫ φ)
      dsimp only at hh
      refine ⟨h, mateSections_injective D TA N (ModuleCat.hom_ext (LinearMap.ext fun m => ?_))⟩
      refine (key N h m).trans ?_
      rw [hh, IsIso.hom_inv_id_assoc]
      exact hφ m
  exact HomologicalComplex.Hom.isIso_of_components S.map

end

end EtaleCoefficient

/-! ### Right DG modules over the coefficients of an ordinary algebra -/

section OneObject

open CochainComplex.HomComplex

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {A : CommAlgCat.{u} k}

namespace OrdinaryDG

/-- The coefficient category of an ordinary algebra. -/
private abbrev Coeff (N : ShuffleAlgebraFunctor k) (A : CommAlgCat.{u} k) : DGCat k :=
  coefficientCategory N (ordinaryAlgebras.obj A)

/-- The only object of the opposite coefficient category. -/
private abbrev pt : (Coeff N A)ᵒᵖ := op PUnit.unit

/-- The only object of the coefficient category. -/
private abbrev ob : Coeff N A := PUnit.unit

/-- The value of a right module at the only object. -/
private abbrev value (M : RightModule k (Coeff N A)) : Cochains k :=
  M.toEnrichedFunctor.obj pt

variable (C : OrdinaryCoefficientSource N A)

/-- The scalars as degree-zero endomorphisms of the only object. -/
private def scal (a : A) : DGHom k 0 (pt : (Coeff N A)ᵒᵖ) pt :=
  C.degreeZero.symm a

/-- The scalar of a degree-zero endomorphism of the only object. -/
private def unscal (γ : DGHom k 0 (pt : (Coeff N A)ᵒᵖ) pt) : A :=
  C.degreeZero γ

private lemma scal_unscal (γ : DGHom k 0 (pt : (Coeff N A)ᵒᵖ) pt) : scal C (unscal C γ) = γ :=
  C.degreeZero.symm_apply_apply γ

private lemma unscal_scal (a : A) : unscal C (scal C a) = a :=
  C.degreeZero.apply_symm_apply a

include C in
private lemma subsingleton_dgHom {n : ℤ} (hn : n ≠ 0) (X Y : (Coeff N A)ᵒᵖ) :
    Subsingleton (DGHom k n X Y) :=
  ModuleCat.isZero_iff_subsingleton.1 (C.otherDegrees n hn)

/-- The action of a scalar on the value of a module. -/
private def act (M : RightModule k (Coeff N A)) (a : A) (i : ℤ) :
    (value M).X i →ₗ[k] (value M).X i :=
  ((M.toEnrichedFunctor.dgMap 0 (scal C a) : Cochain (value M) (value M) 0).v i i
    (add_zero i)).hom

variable {C}

private lemma action (V : OrdinaryModuleSource C) (M : RightModule k (Coeff N A)) (i : ℤ) (a : A)
    (x : (V.functor.obj M).X i) :
    ((V.underlyingIso.hom.app M).f i).hom (a • x) =
      act C M a i (((V.underlyingIso.hom.app M).f i).hom x) := by
  rw [V.action M i a x, cochainEval_apply]
  rfl

/-- A homogeneous map of the values which commutes with the scalars is a homogeneous map of
modules. -/
private lemma exists_dgHom {M M' : RightModule k (Coeff N A)} {n : ℤ}
    (z : Cochain (value M) (value M') n)
    (hz : ∀ (a : A) (p q : ℤ) (h : p + n = q) (x : (value M).X p),
      (z.v p q h).hom (act C M a p x) = act C M' a q ((z.v p q h).hom x)) :
    ∃ η : DGHom k n M M', DGFunctor.dgApp k n pt η = z := by
  let η (X : (Coeff N A)ᵒᵖ) :
      DGHom k n (M.toEnrichedFunctor.obj X) (M'.toEnrichedFunctor.obj X) := z
  have hη : DGFunctor.IsNatural (F := M) (G := M') η := by
    refine DGFunctor.isNatural_def.2 fun X Y p m f h₁ h₂ => ?_
    by_cases hp : p = 0
    · subst hp
      obtain rfl : n = m := by omega
      obtain ⟨X⟩ := X
      obtain ⟨Y⟩ := Y
      cases X
      cases Y
      obtain ⟨a, rfl⟩ : ∃ a, f = scal C a := ⟨_, (scal_unscal C f).symm⟩
      rw [zero_mul, Int.negOnePow_zero, one_smul]
      refine Cochain.ext _ _ fun p q hpq => ?_
      rw [dgComp_v k _ _ h₁ p p q (add_zero p) hpq, dgComp_v k _ _ h₂ p q q hpq (add_zero q),
        zero_mul, mul_zero, Int.negOnePow_zero, one_smul, one_smul]
      ext x
      exact hz a p q hpq x
    · have := subsingleton_dgHom C hp X Y
      rw [Subsingleton.elim f 0, map_zero, map_zero, zero_dgComp, dgComp_zero, smul_zero]
  exact ⟨(DGFunctor.dgHomEquiv k M M' n).symm ⟨η, DGFunctor.mem_natTransSubmodule.2 hη⟩,
    DGFunctor.dgApp_dgHomEquiv_symm_apply k _ _⟩

/-- The components of a homogeneous map of modules commute with the scalars. -/
private lemma dgApp_act {M M' : RightModule k (Coeff N A)} {n : ℤ} (η : DGHom k n M M') (a : A)
    (p q : ℤ) (h : p + n = q) (x : (value M).X p) :
    ((DGFunctor.dgApp k n pt η : Cochain (value M) (value M') n).v p q h).hom (act C M a p x) =
      act C M' a q
        (((DGFunctor.dgApp k n pt η : Cochain (value M) (value M') n).v p q h).hom x) := by
  have h₁ := DGFunctor.dgComp_dgMap_dgApp k η (scal C a) (zero_add n) (add_zero n)
  have h₂ := congrArg (fun z : Cochain (value M) (value M') n => (z.v p q h).hom x) h₁
  rw [zero_mul, Int.negOnePow_zero, one_smul] at h₂
  rw [dgComp_v k _ _ (zero_add n) p p q (add_zero p) h,
    dgComp_v k _ _ (add_zero n) p q q h (add_zero q), zero_mul, mul_zero, Int.negOnePow_zero,
    one_smul, one_smul] at h₂
  exact h₂

/-- The components of a map of modules commute with the scalars. -/
private lemma moduleComponent_act {M M' : RightModule k (Coeff N A)} (φ : M ⟶ M') (a : A) (i : ℤ)
    (x : (value M).X i) :
    ((moduleComponent φ pt).f i).hom (act C M a i x) =
      act C M' a i (((moduleComponent φ pt).f i).hom x) := by
  have h₁ := DGNatTrans.dgComp_dgMap_dgApp φ (scal C a)
  have h₂ := congrArg (fun z : Cochain (value M) (value M') 0 => (z.v i i (add_zero i)).hom x) h₁
  rw [dgComp_v k _ _ (add_zero 0) i i i (add_zero i) (add_zero i),
    dgComp_v k _ _ (zero_add 0) i i i (add_zero i) (add_zero i), zero_mul, Int.negOnePow_zero,
    one_smul, one_smul] at h₂
  exact h₂

/-- A chain map of the values which commutes with the scalars is a map of modules. -/
private lemma exists_hom {M M' : RightModule k (Coeff N A)} (z : value M ⟶ value M')
    (hz : ∀ (a : A) (i : ℤ) (x : (value M).X i),
      (z.f i).hom (act C M a i x) = act C M' a i ((z.f i).hom x)) :
    ∃ φ : M ⟶ M', moduleComponent φ pt = z := by
  let η (X : (Coeff N A)ᵒᵖ) :
      DGHom k 0 (M.toEnrichedFunctor.obj X) (M'.toEnrichedFunctor.obj X) :=
    (Cochain.ofHom z : Cochain (value M) (value M') 0)
  let φ : M ⟶ M' := DGNatTrans.ofDGApp η (fun X => by
      rw [mem_dgCycles, dgDifferential_linearHomComplex]
      exact δ_ofHom z) (fun {X Y} n f => by
      by_cases hn : n = 0
      · subst hn
        obtain ⟨X⟩ := X
        obtain ⟨Y⟩ := Y
        cases X
        cases Y
        obtain ⟨a, rfl⟩ : ∃ a, f = scal C a := ⟨_, (scal_unscal C f).symm⟩
        refine Cochain.ext _ _ fun p q hpq => ?_
        obtain rfl : p = q := by omega
        rw [dgComp_v k _ _ (add_zero 0) p p p (add_zero p) (add_zero p),
          dgComp_v k _ _ (zero_add 0) p p p (add_zero p) (add_zero p), zero_mul,
          Int.negOnePow_zero, one_smul, one_smul]
        ext x
        have h := hz a p x
        rw [show (η pt : Cochain (value M) (value M') 0).v p p (add_zero p) = z.f p from
          Cochain.ofHom_v z p]
        exact h
      · have := subsingleton_dgHom C hn X Y
        rw [Subsingleton.elim f 0, map_zero, map_zero, zero_dgComp, dgComp_zero])
  refine ⟨φ, ?_⟩
  ext1 i
  have h : φ.dgApp pt = η pt := DGNatTrans.dgApp_ofDGApp η _ _ pt
  change ((φ.dgApp pt : Cochain (value M) (value M') 0).v i i (add_zero i)) = z.f i
  rw [h]
  exact Cochain.ofHom_v z i

section Scalars

variable (V : OrdinaryModuleSource C)

variable (N A) in
/-- The representable module of the only object. -/
private def regular : RightModule k (Coeff N A) :=
  ⟨dgRepresentable k (ob : Coeff N A)⟩

/-- The generator of the representable module. -/
private def generator : (V.functor.obj (regular N A)).X 0 :=
  ((V.underlyingIso.inv.app (regular N A)).f 0).hom (dgId k (ob : Coeff N A))

private lemma underlying_inv (M : RightModule k (Coeff N A)) (i : ℤ) (x : (value M).X i) :
    ((V.underlyingIso.hom.app M).f i).hom (((V.underlyingIso.inv.app M).f i).hom x) = x := by
  have h := congrArg (fun t : value M ⟶ value M => (t.f i).hom x)
    (V.underlyingIso.inv_hom_id_app M)
  exact h

private lemma inv_underlying (M : RightModule k (Coeff N A)) (i : ℤ) (x : (V.functor.obj M).X i) :
    ((V.underlyingIso.inv.app M).f i).hom (((V.underlyingIso.hom.app M).f i).hom x) = x := by
  have h := congrArg (fun t : (V.functor ⋙ (ModuleCat.restrictScalars
    (algebraMap k A)).mapHomologicalComplex (.up ℤ)).obj M ⟶ _ => (t.f i).hom x)
    (V.underlyingIso.hom_inv_id_app M)
  exact h

private lemma underlying_generator :
    ((V.underlyingIso.hom.app (regular N A)).f 0).hom (generator V) =
    dgId k (ob : Coeff N A) :=
  underlying_inv V _ 0 _

private lemma act_regular (a : A) (i : ℤ) (x : DGHom k i (ob : Coeff N A) ob) :
    act C (regular N A) a i x =
      dgComp k (X := (ob : Coeff N A)) (Y := ob) (Z := ob) (scal C a) x (zero_add i) := by
  have h := dgPrecomp_v k (ob : Coeff N A) (Y := ob) (Z := ob) (scal C a) i i (add_zero i) x
  rw [← h, ← dgRepresentable_dgMap]
  rfl

private lemma underlying_smul_generator (a : A) :
    ((V.underlyingIso.hom.app (regular N A)).f 0).hom (a • generator V) = scal C a := by
  rw [action, underlying_generator, act_regular, dgComp_dgId]

include V in
private lemma scal_one : scal C (1 : A) = dgId k (ob : Coeff N A) := by
  rw [← underlying_smul_generator V, one_smul, underlying_generator]

include V in
private lemma scal_mul (a b : A) : scal C (a * b) =
    dgComp k (X := (ob : Coeff N A)) (Y := ob) (Z := ob) (scal C a) (scal C b)
      (zero_add 0) := by
  rw [← underlying_smul_generator V, mul_smul, action, underlying_smul_generator, act_regular]

include V in
private lemma scal_op_comp (a b : A) :
    dgComp k (scal C a) (scal C b) (zero_add 0) = scal C (a * b) := by
  rw [mul_comm, scal_mul V]
  refine (dgComp_op k (X := (ob : Coeff N A)) (Y := ob) (Z := ob) (scal C a) (scal C b)
    (zero_add 0)).trans ?_
  rw [zero_mul, Int.negOnePow_zero, one_smul]

end Scalars

end OrdinaryDG

end OneObject

/-! ### The right DG module of a complex of ordinary modules -/

section ComplexModules

open CochainComplex.HomComplex

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {A : CommAlgCat.{u} k}

namespace OrdinaryDG

/-- The underlying complex of modules over the ground ring. -/
private abbrev under (W : CochainComplex (ModuleCat.{u} A) ℤ) : Cochains k :=
  ((ModuleCat.restrictScalars (algebraMap k A)).mapHomologicalComplex (.up ℤ)).obj W

/-- Multiplication by a scalar. -/
private def mulHom (W : CochainComplex (ModuleCat.{u} A) ℤ) (a : A) : under (k := k) W ⟶ under W :=
  ((ModuleCat.restrictScalars (algebraMap k A)).mapHomologicalComplex (.up ℤ)).map
    { f i := ModuleCat.ofHom (LinearMap.lsmul A (W.X i) a)
      comm' i j _ := by
        ext x
        exact map_smul (W.d i j).hom a x }

private lemma mulHom_f_apply (W : CochainComplex (ModuleCat.{u} A) ℤ) (a : A) (i : ℤ) (x : W.X i) :
    ((mulHom (k := k) W a).f i).hom x = a • x := rfl

private lemma mulHom_add (W : CochainComplex (ModuleCat.{u} A) ℤ) (a b : A) :
    mulHom (k := k) W (a + b) = mulHom W a + mulHom W b := by
  ext i x
  exact add_smul a b (show W.X i from x)

private lemma mulHom_smul (W : CochainComplex (ModuleCat.{u} A) ℤ) (r : k) (a : A) :
    mulHom (k := k) W (r • a) = r • mulHom W a := by
  ext i x
  refine (congrArg (fun t : A => t • (show W.X i from x)) (Algebra.smul_def r _)).trans ?_
  exact mul_smul (algebraMap k A r) a (show W.X i from x)

private lemma mulHom_one (W : CochainComplex (ModuleCat.{u} A) ℤ) : mulHom (k := k) W 1 = 𝟙 _ := by
  ext i x
  exact one_smul A (show W.X i from x)

private lemma mulHom_mul (W : CochainComplex (ModuleCat.{u} A) ℤ) (a b : A) :
    mulHom (k := k) W (a * b) = mulHom W a ≫ mulHom W b := by
  ext i x
  refine (congrArg (fun t : A => t • (show W.X i from x)) (mul_comm a b)).trans ?_
  exact mul_smul b a (show W.X i from x)

variable (C : OrdinaryCoefficientSource N A)

/-- The scalars acting on a complex, as a linear map. -/
private def mulCochain (W : CochainComplex (ModuleCat.{u} A) ℤ) :
    DGHom k 0 (pt : (Coeff N A)ᵒᵖ) pt →ₗ[k] DGHom k 0 (under (k := k) W) (under W) where
  toFun γ := (Cochain.ofHom (mulHom W (unscal C γ)) : Cochain (under W) (under W) 0)
  map_add' γ γ' := by
    have h : unscal C (γ + γ') = unscal C γ + unscal C γ' := map_add C.degreeZero γ γ'
    rw [h, mulHom_add, Cochain.ofHom_add]
  map_smul' r γ := by
    have h : unscal C (r • γ) = r • unscal C γ := map_smul C.degreeZero r γ
    rw [h, mulHom_smul]
    refine Cochain.ext _ _ fun p q hpq => ?_
    obtain rfl : p = q := by omega
    exact Cochain.ofHom_v _ _

private lemma mulCochain_scal (W : CochainComplex (ModuleCat.{u} A) ℤ) (a : A) :
    mulCochain C W (scal C a) = (Cochain.ofHom (mulHom W a) : Cochain (under W) (under W) 0) :=
  congrArg (fun t => (Cochain.ofHom (mulHom W t) : Cochain (under (k := k) W) (under W) 0))
    (unscal_scal C a)

/-- The action of all the homogeneous endomorphisms of the only object on a complex. -/
private def allCochain (W : CochainComplex (ModuleCat.{u} A) ℤ) (X Y : (Coeff N A)ᵒᵖ) (n : ℤ) :
    DGHom k n X Y →ₗ[k] DGHom k n (under (k := k) W) (under W) :=
  if h : n = 0 then by
    subst h
    exact mulCochain C W
  else 0

private lemma allCochain_scal (W : CochainComplex (ModuleCat.{u} A) ℤ) (a : A) :
    allCochain C W pt pt 0 (scal C a) =
      (Cochain.ofHom (mulHom W a) : Cochain (under W) (under W) 0) :=
  (LinearMap.congr_fun (dite_eq_left rfl) (scal C a)).trans (mulCochain_scal C W a)

private lemma allCochain_dgDifferential (W : CochainComplex (ModuleCat.{u} A) ℤ)
    {X Y : (Coeff N A)ᵒᵖ}
    (n : ℤ) (γ : DGHom k n X Y) : allCochain C W X Y (n + 1) (dgDifferential k n γ) =
      dgDifferential k n (allCochain C W X Y n γ) := by
  by_cases hn : n = 0
  · subst hn
    have := subsingleton_dgHom C one_ne_zero X Y
    have h₁ : dgDifferential k 0 γ = 0 := Subsingleton.elim (α := DGHom k 1 X Y) _ _
    rw [h₁, map_zero]
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    cases X
    cases Y
    obtain ⟨a, rfl⟩ : ∃ a, γ = scal C a := ⟨_, (scal_unscal C γ).symm⟩
    rw [dgDifferential_linearHomComplex]
    exact ((congrArg (δ 0 1) (allCochain_scal C W a)).trans (δ_ofHom _)).symm
  · have := subsingleton_dgHom C hn X Y
    rw [Subsingleton.elim γ 0, map_zero, map_zero, map_zero, map_zero]

variable {C}

private lemma allCochain_dgId (V : OrdinaryModuleSource C) (W : CochainComplex (ModuleCat.{u} A) ℤ)
    (X : (Coeff N A)ᵒᵖ) : allCochain C W X X 0 (dgId k X) = dgId k (under (k := k) W) := by
  obtain ⟨X⟩ := X
  cases X
  have h : dgId k (pt : (Coeff N A)ᵒᵖ) = scal C 1 := (dgId_op k _).trans (scal_one V).symm
  refine (congrArg _ h).trans ((allCochain_scal C W 1).trans ?_)
  rw [mulHom_one, dgId_linearHomComplex]

private lemma allCochain_dgComp (V : OrdinaryModuleSource C)
    (W : CochainComplex (ModuleCat.{u} A) ℤ)
    {X Y Z : (Coeff N A)ᵒᵖ} {p q n : ℤ} (γ : DGHom k p X Y) (γ' : DGHom k q Y Z) (h : p + q = n) :
    allCochain C W X Z n (dgComp k γ γ' h) =
      dgComp k (allCochain C W X Y p γ) (allCochain C W Y Z q γ') h := by
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · subst hp hq
      obtain rfl : 0 = n := by omega
      obtain ⟨X⟩ := X
      obtain ⟨Y⟩ := Y
      obtain ⟨Z⟩ := Z
      cases X
      cases Y
      cases Z
      obtain ⟨a, rfl⟩ : ∃ a, γ = scal C a := ⟨_, (scal_unscal C γ).symm⟩
      obtain ⟨b, rfl⟩ : ∃ b, γ' = scal C b := ⟨_, (scal_unscal C γ').symm⟩
      refine (congrArg _ (scal_op_comp V a b)).trans ((allCochain_scal C W (a * b)).trans ?_)
      refine Eq.trans ?_ (congrArg₂ (fun s t => dgComp k (X := under (k := k) W)
        (Y := under W) (Z := under W) s t (zero_add 0)) (allCochain_scal C W a)
        (allCochain_scal C W b)).symm
      rw [mulHom_mul, Cochain.ofHom_comp]
      refine Eq.trans ?_ (dgComp_linearHomComplex k _ _ _).symm
      rw [zero_mul, Int.negOnePow_zero, one_smul]
    · have := subsingleton_dgHom C hq Y Z
      rw [Subsingleton.elim γ' 0, map_zero, dgComp_zero, dgComp_zero, map_zero]
  · have := subsingleton_dgHom C hp X Y
    rw [Subsingleton.elim γ 0, map_zero, zero_dgComp, zero_dgComp, map_zero]

/-- The right module of a complex of ordinary modules. -/
private def ofComplex (V : OrdinaryModuleSource C) (W : CochainComplex (ModuleCat.{u} A) ℤ) :
    RightModule k (Coeff N A) :=
  ⟨EnrichedFunctor.ofDGMap (fun _ => under (k := k) W) (fun {X Y} n => allCochain C W X Y n)
    (allCochain_dgDifferential C W) (allCochain_dgId V W) (allCochain_dgComp V W)⟩

private lemma value_ofComplex (V : OrdinaryModuleSource C)
    (W : CochainComplex (ModuleCat.{u} A) ℤ) :
    value (ofComplex V W) = under W := rfl

private lemma act_ofComplex (V : OrdinaryModuleSource C) (W : CochainComplex (ModuleCat.{u} A) ℤ)
    (a : A) (i : ℤ) (x : W.X i) :
    act C (ofComplex V W) a i x = a • x := by
  have h : (ofComplex V W).toEnrichedFunctor.dgMap 0 (scal C a) =
      (Cochain.ofHom (mulHom W a) : Cochain (under (k := k) W) (under W) 0) :=
    (EnrichedFunctor.dgMap_ofDGMap (C := (Coeff N A)ᵒᵖ) (fun _ => under (k := k) W)
      (fun {X Y} n => allCochain C W X Y n) (allCochain_dgDifferential C W) (allCochain_dgId V W)
      (allCochain_dgComp V W) 0 (scal C a)).trans (allCochain_scal C W a)
  have h₂ := congrArg (fun z : Cochain (under (k := k) W) (under W) 0 =>
    (z.v i i (add_zero i)).hom x) h
  refine h₂.trans ?_
  rw [Cochain.ofHom_v]
  rfl

end OrdinaryDG

end ComplexModules

/-! ### Cofibrant DG modules have K-projective underlying complexes -/

section KProjective

open CochainComplex CochainComplex.HomComplex

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {A : CommAlgCat.{u} k}

namespace OrdinaryDG

variable {C : OrdinaryCoefficientSource N A} (V : OrdinaryModuleSource C)
  {M : RightModule k (Coeff N A)} {W W' : CochainComplex (ModuleCat.{u} A) ℤ}

private lemma inv_act (i : ℤ) (a : A) (x : (value M).X i) :
    ((V.underlyingIso.inv.app M).f i).hom (act C M a i x) =
      a • (show (V.functor.obj M).X i from ((V.underlyingIso.inv.app M).f i).hom x) := by
  have h := action V M i a (((V.underlyingIso.inv.app M).f i).hom x)
  rw [underlying_inv] at h
  rw [← h, inv_underlying]

/-- A map of complexes of ordinary modules is a map of DG modules. -/
private lemma exists_sharp (f : V.functor.obj M ⟶ W) : ∃ φ : M ⟶ ofComplex V W,
    ∀ (i : ℤ) (x : (value M).X i), ((moduleComponent φ pt).f i).hom x =
      (f.f i).hom (((V.underlyingIso.inv.app M).f i).hom x) := by
  let z : value M ⟶ value (ofComplex V W) := V.underlyingIso.inv.app M ≫
    ((ModuleCat.restrictScalars (algebraMap k A)).mapHomologicalComplex (.up ℤ)).map f
  have hz (i : ℤ) (x : (value M).X i) : (z.f i).hom x =
    (f.f i).hom (((V.underlyingIso.inv.app M).f i).hom x) := rfl
  obtain ⟨φ, hφ⟩ := exists_hom (C := C) z (fun a i x => by
    rw [hz, hz, inv_act]
    refine (map_smul (f.f i).hom a _).trans ?_
    exact (act_ofComplex V W a i _).symm)
  exact ⟨φ, fun i x => by rw [hφ]; rfl⟩

/-- The map of underlying complexes attached to a map of DG modules. -/
private def flatUnder (φ : M ⟶ ofComplex V W) : under (k := k) (V.functor.obj M) ⟶ under W :=
  V.underlyingIso.hom.app M ≫ moduleComponent φ pt

private lemma flatUnder_apply (φ : M ⟶ ofComplex V W) (i : ℤ) (x : (V.functor.obj M).X i) :
    ((flatUnder V φ).f i).hom x =
      ((moduleComponent φ pt).f i).hom (((V.underlyingIso.hom.app M).f i).hom x) := rfl

/-- The map of complexes of ordinary modules attached to a map of DG modules. -/
private def flat (φ : M ⟶ ofComplex V W) : V.functor.obj M ⟶ W where
  f i := ModuleCat.ofHom
    { toFun x := ((flatUnder V φ).f i).hom x
      map_add' x y := map_add ((flatUnder V φ).f i).hom x y
      map_smul' a x := by
        rw [flatUnder_apply, action, moduleComponent_act]
        exact act_ofComplex V W a i _ }
  comm' i j _ := by
    ext x
    exact congr($((flatUnder V φ).comm i j) x)

private lemma flat_f_apply (φ : M ⟶ ofComplex V W) (i : ℤ) (x : (V.functor.obj M).X i) :
    ((flat V φ).f i).hom x =
      ((moduleComponent φ pt).f i).hom (((V.underlyingIso.hom.app M).f i).hom x) := rfl

private lemma quasiIso_moduleComponent_iff {M M' : RightModule k (Coeff N A)} (φ : M ⟶ M') :
    IsModuleTrivialFibration φ ↔ QuasiIso (moduleComponent φ pt) ∧
      ∀ n : ℤ, Function.Surjective ((moduleComponent φ pt).f n) := by
  refine ⟨fun h => h pt, fun h X => ?_⟩
  obtain ⟨X⟩ := X
  cases X
  exact h

/-- The cone of the identity is acyclic. -/
private lemma acyclic_mappingCone_id (F : CochainComplex (ModuleCat.{u} A) ℤ) :
    (mappingCone (𝟙 F)).Acyclic := by
  intro i
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  have h := (mappingCone.homotopyToZeroOfId F).homologyMap_eq i
  rwa [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at h

/-- The complex of ordinary modules underlying a cofibrant DG module is K-projective. -/
private theorem isKProjective_of_isCofibrantModule (hM : IsCofibrantModule M) :
    CochainComplex.IsKProjective (V.functor.obj M) := by
  -- maps into a shift of an acyclic complex lift to the cone of the identity
  have key (F : CochainComplex (ModuleCat.{u} A) ℤ) (hF : (F⟦(1 : ℤ)⟧).Acyclic)
      (f : V.functor.obj M ⟶ F⟦(1 : ℤ)⟧) : Nonempty (Homotopy f 0) := by
    let P := mappingCone (𝟙 F)
    let p : P ⟶ F⟦(1 : ℤ)⟧ := (mappingCone.triangle (𝟙 F)).mor₃
    have hp : QuasiIso p := ⟨fun i =>
      (quasiIsoAt_iff_exactAt p i (acyclic_mappingCone_id F i)).2 (hF i)⟩
    have hp' (i : ℤ) : Function.Surjective (p.f i) := by
      have h := mappingCone.inl_v_triangle_mor₃_f (𝟙 F) (i + 1) i (by omega)
      have : Epi ((mappingCone.inl (𝟙 F)).v (i + 1) i (by omega) ≫ p.f i) := by
        rw [h]
        infer_instance
      exact (ModuleCat.epi_iff_surjective _).1
        (epi_of_epi ((mappingCone.inl (𝟙 F)).v (i + 1) i _) (p.f i))
    obtain ⟨π, hπ⟩ := exists_sharp V (M := ofComplex V P) (W := F⟦(1 : ℤ)⟧)
      (flat V (𝟙 _) ≫ p)
    have hid : moduleComponent (𝟙 (ofComplex V P)) pt = 𝟙 _ :=
      (moduleEvaluationFunctor pt).map_id (ofComplex V P)
    have hπ' : moduleComponent π pt = ((ModuleCat.restrictScalars
        (algebraMap k A)).mapHomologicalComplex (.up ℤ)).map p := by
      ext i x
      refine (hπ i x).trans ?_
      refine congrArg (p.f i).hom ?_
      refine (flat_f_apply V _ i _).trans ?_
      rw [underlying_inv, hid]
      rfl
    have h₁ : IsModuleTrivialFibration π := by
      rw [quasiIso_moduleComponent_iff, hπ']
      exact ⟨inferInstance, fun n => hp' n⟩
    obtain ⟨φ, hφ⟩ := exists_sharp V f
    obtain ⟨ψ, hψ⟩ := hM _ _ π h₁ φ
    have h₂ : flat V ψ ≫ p = f := by
      ext i x
      have h₃ := hφ i (((V.underlyingIso.hom.app M).f i).hom x)
      rw [inv_underlying, ← hψ, moduleComponent_comp, hπ'] at h₃
      exact h₃
    refine ⟨(Homotopy.ofEq ?_).trans ((((mappingCone.homotopyToZeroOfId F).compRight p).compLeft
      (flat V ψ)).trans (Homotopy.ofEq ?_))⟩
    · rw [Category.id_comp, h₂]
    · rw [zero_comp, comp_zero]
  refine ⟨fun {L} f hL => ?_⟩
  let e : (L⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ L :=
    (shiftFunctorCompIsoId (CochainComplex (ModuleCat.{u} A) ℤ) (-1 : ℤ) (1 : ℤ)
      (neg_add_cancel (1 : ℤ))).app L
  obtain ⟨h⟩ := key (L⟦(-1 : ℤ)⟧) (fun i => (hL i).of_iso e.symm) (f ≫ e.inv)
  refine ⟨(Homotopy.ofEq ?_).trans ((h.compRight e.hom).trans (Homotopy.ofEq zero_comp))⟩
  rw [Category.assoc, e.inv_hom_id, Category.comp_id]

end OrdinaryDG

end KProjective

/-! ### Perfect DG modules are exact in high degrees -/

section HighDegrees

open CochainComplex CochainComplex.HomComplex

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {A : CommAlgCat.{u} k}

namespace OrdinaryDG

variable (C : OrdinaryCoefficientSource N A)

include C in
private lemma subsingleton_dgHom' {n : ℤ} (hn : n ≠ 0) (X Y : Coeff N A) :
    Subsingleton (DGHom k n X Y) :=
  ModuleCat.isZero_iff_subsingleton.1 (C.otherDegrees n hn)

include C in
/-- The value of a finite cell module vanishes in high degrees. -/
private lemma exists_subsingleton_cellModule (P : FiniteCellDG (Coeff N A)) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ < n → Subsingleton ((value (cellModule P)).X n) := by
  let X := (rawCellEmbedding (Coeff N A)).obj ob
  let s (i : X.obj.ι) (j : P.obj.obj.ι) : ℤ := (P.obj.obj.X j).shift - (X.obj.X i).shift
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℤ, ∀ i j, -s i j ≤ n₀ := by
    obtain ⟨n₀, hn₀⟩ := (Set.finite_range (fun p : X.obj.ι × P.obj.obj.ι => -s p.1 p.2)).bddAbove
    exact ⟨n₀, fun i j => hn₀ ⟨(i, j), rfl⟩⟩
  refine ⟨n₀, fun n hn => ?_⟩
  have h (i : X.obj.ι) (j : P.obj.obj.ι) :
      Subsingleton (DGHom k n (X.obj.X i) (P.obj.obj.X j)) := by
    have := subsingleton_dgHom' C (n := n + s i j) (by have := hn₀ i j; omega)
      (X.obj.X i).obj (P.obj.obj.X j).obj
    exact (DGShiftClosure.dgHomEquiv k (X.obj.X i) (P.obj.obj.X j) n).toEquiv.subsingleton
  have h₂ : Subsingleton (DGHom k n X.obj P.obj.obj) :=
    (DGAdditiveClosure.dgHomEquiv k X.obj P.obj.obj n).toEquiv.subsingleton
  have h₃ : Subsingleton (DGHom k n X P.obj) :=
    (DGTwistedObject.dgHomEquiv k X P.obj n).toEquiv.subsingleton
  exact h₃

/-- The cohomology of the value of a module. -/
private def valueHomology (n : ℤ) : RightModule k (Coeff N A) ⥤ ModuleCat.{u} k :=
  moduleEvaluationFunctor pt ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℤ) n

private lemma valueHomology_isInvertedBy (n : ℤ) :
    (moduleWeakEquivalences (k := k) (C := Coeff N A)
      (fun y => canonicalEvaluation y)).IsInvertedBy (valueHomology n) := by
  intro M M' f hf
  have : QuasiIso (moduleComponent f pt) := hf pt
  exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap (moduleComponent f pt) n))

variable {C}

include C in
/-- The cohomology of a perfect module vanishes in high degrees. -/
private lemma exists_isZero_valueHomology {M : RightModule k (Coeff N A)}
    (hM : IsPerfectModule (Coeff N A) M) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ < n → IsZero ((valueHomology n).obj M) := by
  obtain ⟨P, i, r, hir⟩ := hM
  obtain ⟨n₀, hn₀⟩ := exists_subsingleton_cellModule C P
  refine ⟨n₀, fun n hn => ?_⟩
  let W := moduleWeakEquivalences (k := k) (C := Coeff N A) (fun y => canonicalEvaluation y)
  let G := Localization.lift (valueHomology (N := N) (A := A) n) (valueHomology_isInvertedBy n) W.Q
  let e := Localization.fac (valueHomology (N := N) (A := A) n) (valueHomology_isInvertedBy n) W.Q
  have h₁ : IsZero ((valueHomology n).obj (cellModule P)) := by
    have := hn₀ n hn
    have h₂ : IsZero ((value (cellModule P)).X n) := ModuleCat.isZero_of_subsingleton _
    exact (HomologicalComplex.ExactAt.of_isZero h₂).isZero_homology
  have h₂ : IsZero (G.obj (W.Q.obj (cellModule P))) := h₁.of_iso (e.app _)
  have h₃ : IsZero (G.obj (W.Q.obj M)) := by
    rw [IsZero.iff_id_eq_zero, ← G.map_id, ← hir, G.map_comp, h₂.eq_zero_of_tgt (G.map i),
      zero_comp]
  exact h₃.of_iso (e.app _).symm

/-- The complex of ordinary modules underlying a perfect DG module is exact in high degrees. -/
private theorem exists_exactAt_of_isPerfectModule (V : OrdinaryModuleSource C)
    {M : RightModule k (Coeff N A)} (hM : IsPerfectModule (Coeff N A) M) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ < n → (V.functor.obj M).ExactAt n := by
  obtain ⟨n₀, hn₀⟩ := exists_isZero_valueHomology (C := C) hM
  refine ⟨n₀, fun n hn => ?_⟩
  have h₁ : (value M).ExactAt n :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 (hn₀ n hn)
  have h₂ : (under (k := k) (V.functor.obj M)).ExactAt n :=
    h₁.of_iso (V.underlyingIso.app M).symm
  exact (ShortComplex.exact_map_iff_of_faithful ((V.functor.obj M).sc n)
    (ModuleCat.restrictScalars.{u} (algebraMap k A))).1 h₂

end OrdinaryDG

end HighDegrees

/-! ### Restriction of DG modules along a map of ordinary algebras -/

section ScalarChange

open CochainComplex CochainComplex.HomComplex
open AlgebraicTopology

variable {k : Type u} [CommRing k]

namespace OrdinaryDG

section Coefficient

private lemma coefficient_normalizedMap {A B : SAlg k} (f : A ⟶ B) (p : ℕ)
    (x : (normalizedComplex A).X (-(p : ℤ))) :
    coefficient B p (((normalizedMap f).f (-(p : ℤ))).hom x) =
      (f.app (op ⦋p⦌)).hom (coefficient A p x) := by
  let g : A ⋙ toModules k ⟶ B ⋙ toModules k := Functor.whiskerRight f (toModules k)
  have h₁ : (normalizedMap f).f (-(p : ℤ)) ≫ (normalizedDegreeIso B p).hom =
      (normalizedDegreeIso A p).hom ≫ ((normalizedMooreComplex (ModuleCat.{u} k)).map g).f p := by
    have h := HomologicalComplex.extendMap_f ((normalizedMooreComplex (ModuleCat.{u} k)).map g)
      (ComplexShape.embeddingUpIntLE 0) (i := p) (i' := -(p : ℤ)) (by simp)
    refine (congrArg (· ≫ (normalizedDegreeIso B p).hom) h).trans ?_
    simp [normalizedDegreeIso, normalizedChain]
  have h₂ : ((normalizedMooreComplex (ModuleCat.{u} k)).map g).f p ≫
      (inclusionOfMooreComplexMap (B ⋙ toModules k)).f p =
        (inclusionOfMooreComplexMap (A ⋙ toModules k)).f p ≫ g.app (op ⦋p⦌) :=
    congrArg (fun t => HomologicalComplex.Hom.f t p)
      ((inclusionOfMooreComplex (ModuleCat.{u} k)).naturality g)
  have h₃ := congr($h₁ x)
  have h₄ := congr($h₂ ((normalizedDegreeIso A p).hom x))
  exact (congrArg ((inclusionOfMooreComplexMap (B ⋙ toModules k)).f p).hom h₃).trans h₄

variable {N : ShuffleAlgebraFunctor k} {A B : CommAlgCat.{u} k}

private lemma degreeZero_map (f : A ⟶ B) (C : OrdinaryCoefficientSource N A)
    (C' : OrdinaryCoefficientSource N B)
    (γ : (N.functor.obj (ordinaryAlgebras.obj A)).X.X 0) :
    C'.degreeZero (((N.functor.map (ordinaryAlgebras.map f)).hom.f 0).hom γ) =
      f.hom (C.degreeZero γ) := by
  rw [C'.degreeZero_eq, C.degreeZero_eq]
  have h := congrArg (fun t : (N.functor.obj (ordinaryAlgebras.obj A)).X ⟶
    normalizedComplex (ordinaryAlgebras.obj B) => (t.f 0).hom γ) (N.map_eq (ordinaryAlgebras.map f))
  refine (congrArg (coefficient (ordinaryAlgebras.obj B) 0) h).trans ?_
  exact coefficient_normalizedMap (ordinaryAlgebras.map f) 0 _

end Coefficient

section Restriction

variable {N : ShuffleAlgebraFunctor k} {A B : CommAlgCat.{u} k} (f : A ⟶ B)
  {C : OrdinaryCoefficientSource N A} {C' : OrdinaryCoefficientSource N B}

/-- The coefficient functor of a map of ordinary algebras. -/
private abbrev coeffMap (N : ShuffleAlgebraFunctor k) {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    Coeff N A ⟶ Coeff N B :=
  coefficientMap N (ordinaryAlgebras.map f)

private lemma coeffMap_scal (C : OrdinaryCoefficientSource N A) (C' : OrdinaryCoefficientSource N B)
    (a : A) :
    (((N.functor.map (ordinaryAlgebras.map f)).hom.f 0).hom (C.degreeZero.symm a)) =
      C'.degreeZero.symm (f.hom a) := by
  apply C'.degreeZero.injective
  rw [degreeZero_map f C C', LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private lemma act_restrictModule (W : RightModule k (Coeff N B)) (a : A) (i : ℤ)
    (y : (value W).X i) :
    act C (restrictModule (coeffMap N f) W) a i y = act C' W (f.hom a) i y := by
  have h₁ : (restrictModule (coeffMap N f) W).toEnrichedFunctor.dgMap 0 (scal C a) =
      W.toEnrichedFunctor.dgMap 0 (scal C' (f.hom a)) := by
    refine (EnrichedFunctor.comp_dgMap (EnrichedFunctor.op (V := Cochains k) (coeffMap N f))
      W.toEnrichedFunctor (scal C a)).trans ?_
    refine congrArg (W.toEnrichedFunctor.dgMap (X := pt) (Y := pt) 0) ?_
    refine (EnrichedFunctor.op_dgMap (coeffMap N f) (X := pt) (Y := pt) 0 (scal C a)).trans ?_
    exact (EnrichedFunctor.dgMap_apply _ _).trans (coeffMap_scal f C C' a)
  exact congrArg (fun z : Cochain (value W) (value W) 0 => (z.v i i (add_zero i)).hom y) h₁

/-- Transport of the values along an equality of modules commutes with the scalars. -/
private lemma eqToHom_act {M : RightModule k (Coeff N A)} {W : RightModule k (Coeff N B)}
    (h : M = restrictModule (coeffMap N f) W) (e : value M = value W) (a : A) (i : ℤ)
    (y : (value M).X i) :
    ((eqToHom e).f i).hom (act C M a i y) = act C' W (f.hom a) i (((eqToHom e).f i).hom y) := by
  subst h
  exact act_restrictModule f W a i y

/-- Transport of the values along equalities of modules, on homogeneous maps. -/
private lemma eqToHom_dgApp {M M' : RightModule k (Coeff N A)} {W W' : RightModule k (Coeff N B)}
    (h : M = restrictModule (coeffMap N f) W) (h' : M' = restrictModule (coeffMap N f) W')
    (e : value M = value W) (e' : value M' = value W') {n : ℤ} (ξ : DGHom k n M M')
    (η : DGHom k n W W') (hξ : HEq (DGFunctor.dgApp k n pt ξ) (DGFunctor.dgApp k n pt η))
    (p q : ℤ) (hpq : p + n = q) (y : (value M).X p) :
    ((eqToHom e').f q).hom (((DGFunctor.dgApp k n pt ξ :
        Cochain (value M) (value M') n).v p q hpq).hom y) =
      ((DGFunctor.dgApp k n pt η : Cochain (value W) (value W') n).v p q hpq).hom
        (((eqToHom e).f p).hom y) := by
  subst h h'
  exact congrArg (fun z : Cochain (value W) (value W') n => (z.v p q hpq).hom y) (eq_of_heq hξ)

variable (S : AffineScalarSystem N)

/-- The restriction of scalars of DG modules along a map of ordinary algebras. -/
private abbrev res : EnrichedFunctor (Cochains k) (RightModule k (Coeff N B))
    (RightModule k (Coeff N A)) :=
  (S.restriction (ordinaryAlgebras.obj A) (ordinaryAlgebras.obj B) (ordinaryAlgebras.map f)).functor

private lemma value_res (W : RightModule k (Coeff N B)) : value ((res f S).obj W) = value W := by
  rw [show (res f S).obj W = restrictModule (coeffMap N f) W from (S.restriction _ _ _).object_eq W]
  rfl

private lemma restriction_act (W : RightModule k (Coeff N B)) (a : A) (i : ℤ)
    (y : (value ((res f S).obj W)).X i) :
    ((restrictedCoefficientValueIso S f W).hom.f i).hom (act C ((res f S).obj W) a i y) =
      act C' W (f.hom a) i (((restrictedCoefficientValueIso S f W).hom.f i).hom y) :=
  eqToHom_act f ((S.restriction _ _ _).object_eq W) (value_res f S W) a i y

private lemma restriction_dgApp {W W' : RightModule k (Coeff N B)} {n : ℤ} (η : DGHom k n W W')
    (p q : ℤ) (hpq : p + n = q) (y : (value ((res f S).obj W)).X p) :
    ((restrictedCoefficientValueIso S f W').hom.f q).hom
        (((DGFunctor.dgApp k n pt ((res f S).dgMap n η) :
          Cochain (value ((res f S).obj W)) (value ((res f S).obj W')) n).v p q hpq).hom y) =
      ((DGFunctor.dgApp k n pt η : Cochain (value W) (value W') n).v p q hpq).hom
        (((restrictedCoefficientValueIso S f W).hom.f p).hom y) :=
  eqToHom_dgApp f ((S.restriction _ _ _).object_eq W) ((S.restriction _ _ _).object_eq W')
    (value_res f S W) (value_res f S W') ((res f S).dgMap n η) η
    ((S.restriction _ _ _).component_eq W W' n η pt) p q hpq y

end Restriction

end OrdinaryDG

end ScalarChange

/-! ### The ordinary coefficient map -/

section OrdinaryCoefficient

open CochainComplex CochainComplex.HomComplex
open ModuleCat (ExtendScalars.one)

variable {k : Type u} [CommRing k]

namespace OrdinaryDG

variable {N : ShuffleAlgebraFunctor k} {A B : CommAlgCat.{u} k} (f : A ⟶ B)
  {C : OrdinaryCoefficientSource N A} {C' : OrdinaryCoefficientSource N B}
  (V : OrdinaryModuleSource C) (V' : OrdinaryModuleSource C') (S : AffineScalarSystem N)
  {M : RightModule k (Coeff N A)} {M' : RightModule k (Coeff N B)}
  (ι : DGHom k 0 M ((res f S).obj M'))
  (a : ((ModuleCat.extendScalars f.hom.toRingHom).mapHomologicalComplex (.up ℤ)).obj
    (V.functor.obj M) ⟶ V'.functor.obj M')

/-- The ordinary map `a` is the one attached to the homogeneous map `ι`. -/
private def IsOrdinaryMap : Prop :=
  ∀ (n : ℤ) (y : (V.functor.obj M).X n),
    ((V'.underlyingIso.hom.app M').f n).hom ((a.f n).hom
      (ModuleCat.ExtendScalars.one f.hom.toRingHom ((V.functor.obj M).X n) y)) =
    ((restrictedCoefficientValueIso S f M').hom.f n).hom
      (((DGFunctor.dgApp k 0 pt ι : Cochain (value M) (value ((res f S).obj M')) 0).v n n
        (add_zero n)).hom (((V.underlyingIso.hom.app M).f n).hom y))

variable {f V V' S ι a}

/-- The components of the restricted composites with `ι`. -/
private lemma dgComp_res_apply (ha : IsOrdinaryMap f V V' S ι a) {W : RightModule k (Coeff N B)}
    {m : ℤ} (η : DGHom k m M' W) (p q : ℤ) (hpq : p + m = q) (y : (V.functor.obj M).X p) :
    ((restrictedCoefficientValueIso S f W).hom.f q).hom
        (((DGFunctor.dgApp k m pt (dgComp k ι ((res f S).dgMap m η) (zero_add m)) :
          Cochain (value M) (value ((res f S).obj W)) m).v p q hpq).hom
            (((V.underlyingIso.hom.app M).f p).hom y)) =
      ((DGFunctor.dgApp k m pt η : Cochain (value M') (value W) m).v p q hpq).hom
        (((V'.underlyingIso.hom.app M').f p).hom ((a.f p).hom
          (ModuleCat.ExtendScalars.one f.hom.toRingHom ((V.functor.obj M).X p) y))) := by
  rw [ha p y, ← restriction_dgApp, DGFunctor.dgApp_dgComp,
    dgComp_v k _ _ (zero_add m) p p q (add_zero p) hpq, zero_mul, Int.negOnePow_zero, one_smul]
  rfl

section Single

variable {D : OrdinaryCoefficientSource N A} (U : OrdinaryModuleSource D)

include U in
private lemma act_one (M : RightModule k (Coeff N A)) (i : ℤ) (x : (value M).X i) :
    act D M 1 i x = x := by
  have h := action U M i 1 (((U.underlyingIso.inv.app M).f i).hom x)
  rw [one_smul, underlying_inv] at h
  exact h.symm

private lemma act_smul (M : RightModule k (Coeff N A)) (r : k) (a : A) (i : ℤ) (x : (value M).X i) :
    act D M (r • a) i x = r • act D M a i x := by
  have h₁ : scal D (r • a) = r • scal D a := map_smul D.degreeZero.symm r a
  have h₂ : M.toEnrichedFunctor.dgMap 0 (scal D (r • a)) =
      r • M.toEnrichedFunctor.dgMap 0 (scal D a) := by rw [h₁, map_smul]
  have h₃ := congrArg (fun z : Cochain (value M) (value M) 0 => (z.v i i (add_zero i)).hom x) h₂
  refine h₃.trans ?_
  exact congr($(Cochain.smul_v r (M.toEnrichedFunctor.dgMap 0 (scal D a) :
    Cochain (value M) (value M) 0) i i (add_zero i)) x)

include U in
private lemma act_algebraMap (M : RightModule k (Coeff N A)) (r : k) (i : ℤ) (x : (value M).X i) :
    act D M (algebraMap k A r) i x = r • x := by
  rw [Algebra.algebraMap_eq_smul_one, act_smul, act_one U]

/-- A semilinear map in one degree is a homogeneous map of modules. -/
private lemma exists_dgHom_single {M M₂ : RightModule k (Coeff N A)} {n m q : ℤ} (h : n + m = q)
    (φ : (U.functor.obj M).X n →+ (value M₂).X q)
    (hφ : ∀ (a : A) (y : (U.functor.obj M).X n), φ (a • y) = act D M₂ a q (φ y)) :
    ∃ η : DGHom k m M M₂, ∀ y : (U.functor.obj M).X n,
      ((DGFunctor.dgApp k m pt η : Cochain (value M) (value M₂) m).v n q h).hom
        (((U.underlyingIso.hom.app M).f n).hom y) = φ y := by
  have hsmul (r : k) (x : (value M).X n) : ((U.underlyingIso.inv.app M).f n).hom (r • x) =
      algebraMap k A r • (show (U.functor.obj M).X n from
        ((U.underlyingIso.inv.app M).f n).hom x) := by
    rw [← act_algebraMap U, inv_act]
  let ψ : (value M).X n ⟶ (value M₂).X q := ModuleCat.ofHom
    { toFun x := φ (((U.underlyingIso.inv.app M).f n).hom x)
      map_add' x y := (congrArg φ (map_add ((U.underlyingIso.inv.app M).f n).hom x y)).trans
        (map_add φ _ _)
      map_smul' r x := by
        refine (congrArg φ (hsmul r x)).trans ?_
        rw [hφ, act_algebraMap U]
        rfl }
  have hψ (a : A) (x : (value M).X n) : ψ.hom (act D M a n x) = act D M₂ a q (ψ.hom x) :=
    (congrArg φ (inv_act U n a x)).trans (hφ a _)
  obtain ⟨η, hη⟩ := exists_dgHom (C := D) (Cochain.single ψ m) (fun a p q' hpq x => by
    by_cases hp : p = n
    · subst hp
      obtain rfl : q = q' := by omega
      rw [Cochain.single_v]
      exact hψ a x
    · rw [Cochain.single_v_eq_zero _ _ _ _ _ hp]
      exact (map_zero (act D M₂ a q')).symm)
  refine ⟨η, fun y => ?_⟩
  rw [hη, Cochain.single_v]
  exact congrArg φ (inv_underlying U M n y)

end Single

/-- The complex concentrated in degree zero on a module. -/
private abbrev testComplex (I : ModuleCat.{u} B) : CochainComplex (ModuleCat.{u} B) ℤ :=
  (HomologicalComplex.single (ModuleCat.{u} B) (.up ℤ) 0).obj I

private lemma restrictedIso_inv_hom (W : RightModule k (Coeff N B)) (i : ℤ) (x : (value W).X i) :
    ((restrictedCoefficientValueIso S f W).hom.f i).hom
      (((restrictedCoefficientValueIso S f W).inv.f i).hom x) = x := by
  have h := congrArg (fun t : value W ⟶ value W => (t.f i).hom x)
    (restrictedCoefficientValueIso S f W).inv_hom_id
  exact h

private lemma restrictedIso_injective (W : RightModule k (Coeff N B)) (i : ℤ) :
    Function.Injective ((restrictedCoefficientValueIso S f W).hom.f i).hom := by
  intro x y h
  have h₁ := congrArg ((restrictedCoefficientValueIso S f W).inv.f i).hom h
  have h₂ (z : (value ((res f S).obj W)).X i) :
      ((restrictedCoefficientValueIso S f W).inv.f i).hom
        (((restrictedCoefficientValueIso S f W).hom.f i).hom z) = z :=
    congrArg (fun t : value ((res f S).obj W) ⟶ value ((res f S).obj W) => (t.f i).hom z)
      (restrictedCoefficientValueIso S f W).hom_inv_id
  rwa [h₂, h₂] at h₁

/-- The ordinary map attached to a corepresenting homogeneous map is an isomorphism. -/
private theorem isIso_of_isOrdinaryMap (ha : IsOrdinaryMap f V V' S ι a)
    (hι : ∀ (W : RightModule k (Coeff N B)) (m : ℤ), Function.Bijective
      (fun η : DGHom k m M' W => dgComp k ι ((res f S).dgMap m η) (zero_add m))) : IsIso a := by
  have (n : ℤ) : IsIso (a.f n) := by
    let F := ModuleCat.extendScalars f.hom.toRingHom
    let K := (V.functor.obj M).X n
    let K' := (V'.functor.obj M').X n
    let an : F.obj K ⟶ K' := a.f n
    let one (y : K) : F.obj K := ModuleCat.ExtendScalars.one f.hom.toRingHom K y
    change IsIso an
    rw [isIso_iff_coyoneda_map_bijective]
    intro I
    let W := ofComplex V' (testComplex I)
    let s : (testComplex I).X 0 ≅ I := HomologicalComplex.singleObjXSelf (.up ℤ) 0 I
    have hs (x : I) : s.hom.hom (s.inv.hom x) = x := congr($(s.inv_hom_id) x)
    have hs' (x : (testComplex I).X 0) : s.inv.hom (s.hom.hom x) = x := congr($(s.hom_inv_id) x)
    refine ⟨fun g₁ g₂ h => ?_, fun h => ?_⟩
    · have hφ (g : K' ⟶ I) : ∃ η : DGHom k (-n) M' W, ∀ y : K',
          ((DGFunctor.dgApp k (-n) pt η : Cochain (value M') (value W) (-n)).v n 0
            (by omega)).hom (((V'.underlyingIso.hom.app M').f n).hom y) =
              s.inv.hom (g.hom y) :=
        exists_dgHom_single V' (M₂ := W) (by omega) (g ≫ s.inv).hom.toAddMonoidHom (fun b y => by
          refine ((g ≫ s.inv).hom.map_smul b y).trans ?_
          exact (act_ofComplex V' (testComplex I) b 0 _).symm)
      obtain ⟨η₁, hη₁⟩ := hφ g₁
      obtain ⟨η₂, hη₂⟩ := hφ g₂
      have hη : η₁ = η₂ := by
        apply (hι W (-n)).1
        refine DGFunctor.dgHom_ext k fun X => ?_
        obtain ⟨X⟩ := X
        cases X
        refine Cochain.ext _ _ fun p q hpq => ?_
        ext x
        apply restrictedIso_injective (f := f) (S := S)
        rw [← underlying_inv V M p x]
        refine (dgComp_res_apply ha η₁ p q hpq _).trans
          (Eq.trans ?_ (dgComp_res_apply ha η₂ p q hpq _).symm)
        by_cases hp : p = n
        · subst hp
          obtain rfl : q = 0 := by omega
          rw [hη₁, hη₂]
          exact congrArg s.inv.hom congr($h (one _))
        · have : Subsingleton ((testComplex I).X q) := ModuleCat.subsingleton_of_isZero
            (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 I q (by omega))
          exact Subsingleton.elim (α := (testComplex I).X q) _ _
      ext y
      have h₁ := (hη₁ y).symm.trans ((congrArg (fun η : DGHom k (-n) M' W =>
        ((DGFunctor.dgApp k (-n) pt η : Cochain (value M') (value W) (-n)).v n 0
            (by omega)).hom (((V'.underlyingIso.hom.app M').f n).hom y)) hη).trans (hη₂ y))
      have h₂ := congrArg s.hom.hom h₁
      rwa [hs, hs] at h₂
    · let κ := restrictedCoefficientValueIso S f W
      have hone (b : A) (y : K) : one (b • y) = f.hom b • one y :=
        ModuleCat.ExtendScalars.one_smul f.hom.toRingHom b y
      let φ : K →+ (value ((res f S).obj W)).X 0 :=
        (κ.inv.f 0).hom.toAddMonoidHom.comp ((h ≫ s.inv).hom.toAddMonoidHom.comp
          (ModuleCat.ExtendScalars.one f.hom.toRingHom K))
      have hφ' (y : K) : (κ.hom.f 0).hom (φ y) = s.inv.hom (h.hom (one y)) :=
        restrictedIso_inv_hom W 0 _
      have hφ (b : A) (y : K) : φ (b • y) = act C ((res f S).obj W) b 0 (φ y) := by
        apply restrictedIso_injective (f := f) (S := S)
        refine (hφ' (b • y)).trans ?_
        refine Eq.trans ?_ (restriction_act (C' := C') f S W b 0 (φ y)).symm
        refine Eq.trans ?_ (congrArg (act C' W (f.hom b) 0) (hφ' y)).symm
        rw [hone, map_smul, map_smul]
        exact (act_ofComplex V' (testComplex I) (f.hom b) 0 _).symm
      obtain ⟨ζ, hζ⟩ := exists_dgHom_single V (n := n) (m := -n) (by omega) φ hφ
      obtain ⟨η, hη⟩ := (hι W (-n)).2 ζ
      let g₀ : (value M').X n ⟶ (value W).X 0 :=
        (DGFunctor.dgApp k (-n) pt η : Cochain (value M') (value W) (-n)).v n 0 (by omega)
      let g : K' ⟶ I := ModuleCat.ofHom
        { toFun y := s.hom.hom (g₀.hom (((V'.underlyingIso.hom.app M').f n).hom y))
          map_add' x y := by
            refine (congrArg (fun t => s.hom.hom (g₀.hom t))
              (map_add ((V'.underlyingIso.hom.app M').f n).hom x y)).trans ?_
            exact (congrArg s.hom.hom (map_add g₀.hom _ _)).trans (map_add s.hom.hom _ _)
          map_smul' b y := by
            rw [action]
            refine (congrArg s.hom.hom (dgApp_act η b n 0 (by omega) _)).trans ?_
            refine (congrArg s.hom.hom (act_ofComplex V' (testComplex I) b 0 _)).trans ?_
            exact map_smul s.hom.hom b _ }
      refine ⟨g, ?_⟩
      refine ModuleCat.ExtendScalars.hom_ext_one _ fun y => ?_
      have h₁ := dgComp_res_apply ha η n 0 (by omega) y
      dsimp only at hη
      rw [hη, hζ] at h₁
      refine (congrArg s.hom.hom (h₁.symm.trans (hφ' y))).trans ?_
      exact hs _
  exact HomologicalComplex.Hom.isIso_of_components a

end OrdinaryDG

end OrdinaryCoefficient

/-! ### The counit on the étale complex of a K-projective complex -/

section BoundedAbove

section Resolution

variable {A : Type u} [CommRing A]

/-- A K-projective complex which is exact in high degrees has a bounded above resolution by
projective modules. -/
private lemma exists_homotopyEquiv_projective (K : CochainComplex (ModuleCat.{u} A) ℤ)
    [K.IsKProjective] (n : ℤ) (hK : ∀ i : ℤ, n < i → K.ExactAt i) :
    ∃ (Q : CochainComplex (ModuleCat.{u} A) ℤ) (_ : Q.IsStrictlyLE n)
      (_ : ∀ i, Projective (Q.X i)), Nonempty (HomotopyEquiv Q K) := by
  have : K.IsLE n := (CochainComplex.isLE_iff K n).2 hK
  have : QuasiIso (K.ιTruncLE n) := (CochainComplex.quasiIso_ιTruncLE_iff K n).2 this
  -- a projective resolution is the opposite of an injective resolution
  let e := CochainComplex.opEquivalence (ModuleCat.{u} A)
  have := CochainComplex.isStrictlyGE_opEquivalence_obj _ (K.truncLE n) n
  obtain ⟨I, i, hi, hI, _⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
    (e.functor.obj (op (K.truncLE n))) (-n)
  let π : (e.inverse.obj I).unop ⟶ K :=
    (e.unitIso.hom.app (op (K.truncLE n)) ≫ e.inverse.map i).unop ≫ K.ιTruncLE n
  have hπ : QuasiIso π := by
    have := DerivedCategory.Opposite.cochain_inverse_map_quasiIso (ModuleCat.{u} A) i hi
    have : QuasiIso ((e.unitIso.hom.app (op (K.truncLE n)) ≫ e.inverse.map i).unop) :=
      inferInstanceAs (QuasiIso ((e.inverse.map i).unop ≫
        (e.unitIso.hom.app (op (K.truncLE n))).unop))
    exact quasiIso_comp _ _
  have hQ : (e.inverse.obj I).unop.IsStrictlyLE n :=
    CochainComplex.isStrictlyLE_opEquivalence_inverse_obj _ I n
  have hQ' (j : ℤ) : Projective ((e.inverse.obj I).unop.X j) :=
    inferInstanceAs (Projective (I.X (-j)).unop)
  have := CochainComplex.isKProjective_of_projective (e.inverse.obj I).unop n
  rw [CochainComplex.IsKProjective.quasiIso_iff] at hπ
  obtain ⟨g, -⟩ := hπ
  exact ⟨_, hQ, hQ', ⟨g⟩⟩

end Resolution

section Counit

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {A B : CommRingCat.{u}} {f : A ⟶ B}

/-- The counit of the derived inverse image is an isomorphism on the étale complex of a
K-projective complex which is exact in high degrees. -/
private theorem isIso_counit_associatedEtaleComplex {D : EtaleRingedMapSource O (Spec.map f)}
    (L : EtaleDerivedPullbackSource D) (J : AffineEtaleModuleSource O A)
    (T : ∀ {R : CommRingCat.{u}} (b : A ⟶ R), TildeAffinePullbackSource b)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) [K.IsKProjective] (n : ℤ)
    (hK : ∀ i : ℤ, n < i → K.ExactAt i) :
    IsIso ((etaleDerivedPullbackCounit L).app (associatedEtaleComplex J K)) := by
  obtain ⟨Q, hQ, hQ', ⟨g⟩⟩ := exists_homotopyEquiv_projective K n hK
  let F := J.functor.mapHomologicalComplex (.up ℤ)
  let e : HomotopyEquiv (F.obj Q) (F.obj K) := J.functor.mapHomotopyEquiv g
  have hF : CochainComplex.IsStrictlyLE (F.obj Q) n := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact J.functor.map_isZero (Q.isZero_of_isStrictlyLE n i hi)
  have h₁ : IsIso ((etaleDerivedPullbackCounit L).app (F.obj Q)) :=
    isIso_derivedPullbackCounit_app L (F.obj Q) n fun i =>
      hasProjectiveStalks_functor_obj J (Q.X i) T
  have h₂ : IsIso (DerivedCategory.Q.map e.hom) := by
    have := e.quasiIso_hom
    infer_instance
  have h₃ : IsIso ((etalePullbackBeforeDeriving D).map e.hom) := by
    have : QuasiIso (((etaleModulePullback D).mapHomologicalComplex (.up ℤ)).map e.hom) :=
      ((etaleModulePullback D).mapHomotopyEquiv e).quasiIso_hom
    exact inferInstanceAs (IsIso (DerivedCategory.Q.map
      (((etaleModulePullback D).mapHomologicalComplex (.up ℤ)).map e.hom)))
  have h₄ := (etaleDerivedPullbackCounit L).naturality e.hom
  have h₅ : IsIso ((DerivedCategory.Q ⋙ etaleDerivedPullback L).map e.hom) :=
    inferInstanceAs (IsIso ((etaleDerivedPullback L).map (DerivedCategory.Q.map e.hom)))
  have h₆ : IsIso ((DerivedCategory.Q ⋙ etaleDerivedPullback L).map e.hom ≫
      (etaleDerivedPullbackCounit L).app (F.obj K)) := by
    rw [h₄]
    infer_instance
  have h₇ : IsIso ((etaleDerivedPullbackCounit L).app (F.obj K)) :=
    IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ etaleDerivedPullback L).map e.hom) _
  exact h₇

end Counit

end BoundedAbove

/-! ### The coefficient family map -/

section Main

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {S : AffineScalarSystem N}
  {R : DGFrame k (oppositeCategory (scalarCategory k))} {r : ScalarFramePoint R}
  {P : StrictPerfectSystem N S} {A B : CommAlgCat.{u} k} {f : A ⟶ B}

/-- The ordinary coefficient map is an isomorphism. -/
private theorem isIso_ordinaryCoefficientMap {C : OrdinaryCoefficientSource N A}
    {C' : OrdinaryCoefficientSource N B} {V : OrdinaryModuleSource C} {V' : OrdinaryModuleSource C'}
    {E : ((underivedModuliFunctor R P).obj A) _⦋0⦌} (a : OrdinaryCoefficientMap r P f V V' E) :
    IsIso a.map := by
  let x := E.obj r.point
  let ι := P.unit (ordinaryAlgebras.obj A) (ordinaryAlgebras.obj B) (ordinaryAlgebras.map f) x
  refine OrdinaryDG.isIso_of_isOrdinaryMap (S := S) (V := V) (V' := V')
    (M := vertexModule r P A E)
    (M' := vertexModule r P B (((underivedModuliFunctor R P).map f).app (op ⦋0⦌) E)) (ι := ι) ?_ ?_
  · intro n y
    refine (a.unit_eq n y).trans ?_
    rw [cochainEval_apply]
    rfl
  · intro W m
    let e := P.homIso (ordinaryAlgebras.obj A) (ordinaryAlgebras.obj B) (ordinaryAlgebras.map f) x W
    have h : Function.Bijective (e.hom.f m).hom :=
      ConcreteCategory.bijective_of_isIso (e.hom.f m)
    have h' : (fun η : DGHom k m (vertexModule r P B
        (((underivedModuliFunctor R P).map f).app (op ⦋0⦌) E)) W =>
          dgComp k ι ((OrdinaryDG.res f S).dgMap m η) (zero_add m)) = (e.hom.f m).hom :=
      funext fun η => (P.hom_formula _ _ _ x W m η).symm
    exact (congrArg Function.Bijective h').mpr h

/-- The tilde pullback sources of all the maps out of an ordinary algebra. -/
private def tildeSource {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {L : EtalePullbackSystem O}
    {Z : OrdinaryComplexSourceSystem r P O L} (D : CoefficientMapSystem Z) (A : CommAlgCat.{u} k)
    {T : CommRingCat.{u}} (b : CommRingCat.of A ⟶ T) : TildeAffinePullbackSource b :=
  letI : Algebra k T := (b.hom.comp (algebraMap k A)).toAlgebra
  D.tilde (CommAlgCat.ofHom (X := A) (Y := T) { b.hom with commutes' := fun _ => rfl })

end Main

set_option linter.style.longLine false in
/-- The displayed scalar comparison is an isomorphism; its source map is already fixed independently. -/
public theorem classical_coefficient_family_map_isIso (k : Type u) [CommRing k]
    (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N)
    (R : DGFrame k (oppositeCategory (scalarCategory k))) (r : ScalarFramePoint R)
    (P : StrictPerfectSystem N S) (O : ∀ X : Scheme.{u}, EtaleStructureSource X)
    (L : EtalePullbackSystem O) (Z : OrdinaryComplexSourceSystem r P O L) (D : CoefficientMapSystem Z)
    (A B : CommAlgCat.{u} k) (f : A ⟶ B) (E : ((underivedModuliFunctor R P).obj A) _⦋0⦌) :
  IsIso (coefficientFamilyMap D f E) := by
  let K := vertexOrdinaryComplex r P A (Z.module A) E
  have hE := ((P.realization (ordinaryAlgebras.obj A)).obj (E.obj r.point)).property
  have : CochainComplex.IsKProjective K :=
    OrdinaryDG.isKProjective_of_isCofibrantModule (Z.module A) hE.1
  obtain ⟨n, hn⟩ := OrdinaryDG.exists_exactAt_of_isPerfectModule (Z.module A) hE.2
  have h₁ := isIso_counit_associatedEtaleComplex
    (L.derived (Spec.map (CommRingCat.ofHom f.hom.toRingHom))) (Z.etale A) (tildeSource D A) K n hn
  have h₂ : IsIso (D.ordinary f E).map := isIso_ordinaryCoefficientMap _
  have h₃ : IsIso (D.etale f E).map :=
    isIso_etaleCoefficientMap (tildeSource D A) (tildeSource D B) (D.etale f E)
  have h₄ : IsIso (DerivedCategory.Q.map (D.etale f E).map) := inferInstance
  exact IsIso.comp_isIso' h₁ h₄
