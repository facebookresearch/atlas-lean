/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonClassicalCoefficientFamilyUnit

/-!
# Composition of classical coefficient family maps

The coefficient map of a composite agrees with the two successive maps under the
native derived pullback comparison.
-/

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false

universe u

attribute [local instance] HasDerivedCategory.standard

namespace ClassicalCoefficientComposition

noncomputable section

private theorem mate_comp {X Y Z : Type*} [Category* X] [Category* Y] [Category* Z]
    {F : X ⥤ Y} {G : Y ⥤ Z} {H : X ⥤ Z} {F' : Y ⥤ X} {G' : Z ⥤ Y} {H' : Z ⥤ X}
    (i : F ⊣ F') (j : G ⊣ G') (k : H ⊣ H') (α : H ⟶ F ⋙ G) (β : G' ⋙ F' ⟶ H')
    (h : conjugateEquiv (i.comp j) k α = β) {M : X} {N : Y} {P : Z}
    (a : F.obj M ⟶ N) (b : G.obj N ⟶ P) :
    k.homEquiv M P (α.app M ≫ G.map a ≫ b) =
      i.homEquiv M N a ≫ F'.map (j.homEquiv N P b) ≫ β.app P := by
  have e := unit_conjugateEquiv (i.comp j) k α M
  rw [h] at e
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit, ← e,
    Category.assoc, ← β.naturality, ← Category.assoc, ← Adjunction.homEquiv_unit,
    Adjunction.comp_homEquiv]
  change i.homEquiv M _ (j.homEquiv _ P (G.map a ≫ b)) ≫ β.app P = _
  rw [Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, Category.assoc]

open Scheme.Modules

private structure Transfer {X Y : Scheme.{u}} (M : X.Modules) (N : Y.Modules) where
  base : Y ⟶ X
  hom : (pullback base).obj M ⟶ N

namespace Transfer

variable {X Y Z W : Scheme.{u}} {M : X.Modules} {N : Y.Modules} {P : Z.Modules} {Q : W.Modules}

private def comp (a : Transfer M N) (b : Transfer N P) : Transfer M P :=
  ⟨b.base ≫ a.base, (pullbackComp b.base a.base).inv.app M ≫
    (pullback b.base).map a.hom ≫ b.hom⟩

private def sections (a : Transfer M N) (U : X.Opens) : Γ(M, U) ⟶ Γ(N, a.base ⁻¹ᵁ U) :=
  ((pullbackPushforwardAdjunction a.base).homEquiv M N a.hom).app U

private theorem comp_sections (a : Transfer M N) (b : Transfer N P) (U : X.Opens) :
    (a.comp b).sections U = a.sections U ≫ b.sections (a.base ⁻¹ᵁ U) := by
  have h := mate_comp (pullbackPushforwardAdjunction a.base) (pullbackPushforwardAdjunction b.base)
    (pullbackPushforwardAdjunction (b.base ≫ a.base)) _ _
    (conjugateEquiv_pullbackComp_inv b.base a.base) a.hom b.hom
  refine (congrArg (fun t => t.app U) h).trans ?_
  exact congrArg (a.sections U ≫ ·) (Category.comp_id (b.sections (a.base ⁻¹ᵁ U)))

private theorem ext_sections (a b : Transfer M N) (h : a.base = b.base)
    (e : ∀ U, HEq (a.sections U) (b.sections U)) : a = b := by
  obtain ⟨f, a⟩ := a
  obtain ⟨g, b⟩ := b
  change f = g at h
  subst g
  congr 1
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  exact Scheme.Modules.hom_ext _ _ fun U => eq_of_heq (e U)

private theorem assoc (a : Transfer M N) (b : Transfer N P) (c : Transfer P Q) :
    (a.comp b).comp c = a.comp (b.comp c) := by
  apply ext_sections _ _ (Category.assoc _ _ _).symm
  intro U
  rw [comp_sections, comp_sections, comp_sections, comp_sections, Category.assoc]
  rfl

private def top (a : Transfer M N) : Γ(M, ⊤) ⟶ Γ(N, ⊤) := a.sections ⊤

private theorem comp_top (a : Transfer M N) (b : Transfer N P) :
    (a.comp b).top = a.top ≫ b.top := comp_sections a b ⊤

private theorem top_mk (f : Y ⟶ X) (a : (pullback f).obj M ⟶ N) :
    (Transfer.mk f a).top = globalPullbackUnit f M ≫ a.app ⊤ := by
  simp [top, sections, Adjunction.homEquiv_unit, globalPullbackUnit]

private def cart (f : Y ⟶ X) (M : X.Modules) : Transfer M ((pullback f).obj M) :=
  ⟨f, 𝟙 _⟩

private theorem cancel_cart (f : Y ⟶ X) (a b : Transfer ((pullback f).obj M) P)
    (h : a.base = b.base) (e : (cart f M).comp a = (cart f M).comp b) : a = b := by
  obtain ⟨g, a⟩ := a
  obtain ⟨g', b⟩ := b
  change g = g' at h
  subst g'
  have he := eq_of_heq (Transfer.mk.inj e).2
  simp only [cart, cancel_epi] at he
  exact congrArg (Transfer.mk g) he

private def square (a : Transfer M N) {U V : Scheme.{u}} (p : U ⟶ X) (q : V ⟶ Y)
    (t : V ⟶ U) (e : t ≫ p = q ≫ a.base) : Transfer ((pullback p).obj M) ((pullback q).obj N) :=
  ⟨t, (pullbackComp t p ≪≫ pullbackCongr e ≪≫ (pullbackComp q a.base).symm).hom.app M ≫
    (pullback q).map a.hom⟩

private theorem square_spec (a : Transfer M N) {U V : Scheme.{u}} (p : U ⟶ X) (q : V ⟶ Y)
    (t : V ⟶ U) (e : t ≫ p = q ≫ a.base) :
    (cart p M).comp (a.square p q t e) = a.comp (cart q N) := by
  suffices ∀ (g : V ⟶ X) (b : (pullback g).obj M ⟶ (pullback q).obj N) (h : t ≫ p = g),
      (cart p M).comp (Transfer.mk t ((pullbackComp t p).hom.app M ≫
        (pullbackCongr h).hom.app M ≫ b)) = Transfer.mk g b by
    simpa only [square, comp, cart, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
      Category.assoc, Category.comp_id] using this _ (a.comp (cart q N)).hom e
  intro g b h
  subst g
  simp [comp, cart, pullbackCongr]

private def test (a : Transfer M N) (U : X.Etale) : Transfer ((pullback U.hom).obj M)
    ((pullback ((etaleBaseChange a.base).obj U).hom).obj N) :=
  a.square U.hom _ (Limits.pullback.fst U.hom a.base) Limits.pullback.condition

private def restrict (M : X.Modules) {U V : X.Etale} (e : U ⟶ V) :
    Transfer ((pullback V.hom).obj M) ((pullback U.hom).obj M) :=
  ⟨e.left, (pullbackComp e.left V.hom).hom.app M ≫
    (pullbackCongr (show e.left ≫ V.hom = U.hom by cat_disch)).hom.app M⟩

private theorem cart_restrict (M : X.Modules) {U V : X.Etale} (e : U ⟶ V) :
    (cart V.hom M).comp (restrict M e) = cart U.hom M := by
  suffices ∀ (f : U.left ⟶ X) (h : e.left ≫ V.hom = f),
      (cart V.hom M).comp (Transfer.mk e.left ((pullbackComp e.left V.hom).hom.app M ≫
        (pullbackCongr h).hom.app M)) = cart f M from this _ (by cat_disch)
  intro f h
  subst f
  simp [comp, cart, pullbackCongr]

private theorem cart_test (a : Transfer M N) (U : X.Etale) :
    (cart U.hom M).comp (a.test U) = a.comp (cart ((etaleBaseChange a.base).obj U).hom N) :=
  square_spec _ _ _ _ _

private theorem test_comp (a : Transfer M N) (b : Transfer N P) (U : X.Etale) :
    ((a.comp b).test U).comp (restrict P ((etaleBaseChangeComp b.base a.base).inv.app U)) =
      (a.test U).comp (b.test ((etaleBaseChange a.base).obj U)) := by
  apply cancel_cart U.hom
  · change ((etaleBaseChangeComp b.base a.base).inv.app U).left ≫
        Limits.pullback.fst U.hom (b.base ≫ a.base) =
      Limits.pullback.fst (Limits.pullback.snd U.hom a.base) b.base ≫
        Limits.pullback.fst U.hom a.base
    rw [← MorphismProperty.Over.pullbackComp_left_fst_fst b.base a.base U]
    simp [etaleBaseChangeComp]
  · rw [← assoc, cart_test, assoc, cart_restrict, ← assoc, cart_test, assoc, assoc, cart_test]
    rfl

end Transfer

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {L : EtalePullbackSystem O}
  {C : EtalePushforwardCoherence L}

private theorem derived_comp {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (H : EtaleCompositeDerivationSource C f g) {p : X ⟶ Z} (hp : p = f ≫ g)
    {M : CochainComplex (EtaleModules O Z) ℤ} {N : CochainComplex (EtaleModules O Y) ℤ}
    {P P' : CochainComplex (EtaleModules O X) ℤ} (hP : P' = P)
    (a : ((etaleModulePullback (L.ringed g)).mapHomologicalComplex (.up ℤ)).obj M ⟶ N)
    (b : ((etaleModulePullback (L.ringed f)).mapHomologicalComplex (.up ℤ)).obj N ⟶ P)
    (c : ((etaleModulePullback (L.ringed p)).mapHomologicalComplex (.up ℤ)).obj M ⟶ P')
    (hc : HEq c ((etaleRawComplexComp C f g).inv.app M ≫
      ((etaleModulePullback (L.ringed f)).mapHomologicalComplex (.up ℤ)).map a ≫ b)) :
    HEq ((etaleDerivedPullbackCounit (L.derived p)).app M ≫ DerivedCategory.Q.map c)
      ((etaleDerivedComp H).hom.app (DerivedCategory.Q.obj M) ≫
        (etaleDerivedPullback (L.derived f)).map
          ((etaleDerivedPullbackCounit (L.derived g)).app M ≫ DerivedCategory.Q.map a) ≫
        (etaleDerivedPullbackCounit (L.derived f)).app N ≫ DerivedCategory.Q.map b) := by
  subst p P'
  rw [eq_of_heq hc]
  apply heq_of_eq
  let := H.isLeftDerived
  have e : (etaleDerivedComp H).hom.app (DerivedCategory.Q.obj M) ≫
      (etaleCompositeDerivedComparison C f g).app M =
        (etaleDerivedPullbackCounit (L.derived (f ≫ g))).app M := by
    simpa only [etaleDerivedComp, Functor.leftDerivedUnique, Functor.leftDerivedNatIso,
      Iso.refl_hom, NatTrans.id_app, Category.comp_id] using
      Functor.leftDerivedNatTrans_app (etaleDerivedPullback (L.derived (f ≫ g)))
        (etaleDerivedPullback (L.derived g) ⋙ etaleDerivedPullback (L.derived f))
        (etaleDerivedPullbackCounit (L.derived (f ≫ g))) (etaleCompositeDerivedComparison C f g)
        (HomologicalComplex.quasiIso (EtaleModules O Z) (.up ℤ)) (𝟙 _) M
  rw [← e]
  have hn := (etaleDerivedPullbackCounit (L.derived f)).naturality a
  dsimp only [Functor.comp_map, etalePullbackBeforeDeriving] at hn
  simp only [etaleCompositeDerivedComparison, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.assoc, Functor.map_comp]
  erw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.id_comp, Category.id_comp, reassoc_of% hn]

private def unitValue {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    (a : (ModuleCat.extendScalars f).obj M ⟶ N) (x : M) : N :=
  a.hom ((ModuleCat.ExtendRestrictScalarsAdj.Unit.map f).hom x)

section Affine

variable {A B D : CommRingCat.{u}} {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
  {P P' : ModuleCat.{u} D}

private theorem tilde_ext (a b : Transfer ((tilde.functor A).obj M) ((tilde.functor B).obj N))
    (h : a.base = b.base) (e : ∀ x : M, a.top ((tilde.isoTop M).hom.hom x) =
      b.top ((tilde.isoTop M).hom.hom x)) : a = b := by
  obtain ⟨f, a⟩ := a
  obtain ⟨g, b⟩ := b
  change f = g at h
  subst g
  congr 1
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply ((tilde.adjunction (R := A)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext x
  exact e x

private theorem tilde_comp {f : A ⟶ B} {g : B ⟶ D}
    (a : Transfer ((tilde.functor A).obj M) ((tilde.functor B).obj N))
    (b : Transfer ((tilde.functor B).obj N) ((tilde.functor D).obj P))
    (c : Transfer ((tilde.functor A).obj M) ((tilde.functor D).obj P'))
    (h : c.base = b.base ≫ a.base) (hP : P' = P)
    (u : (ModuleCat.extendScalars f.hom).obj M ⟶ N)
    (v : (ModuleCat.extendScalars g.hom).obj N ⟶ P)
    (w : (ModuleCat.extendScalars (f ≫ g).hom).obj M ⟶ P')
    (ha : ∀ x : M, a.top ((tilde.isoTop M).hom.hom x) =
      (tilde.isoTop N).hom.hom (unitValue f.hom u x))
    (hb : ∀ x : N, b.top ((tilde.isoTop N).hom.hom x) =
      (tilde.isoTop P).hom.hom (unitValue g.hom v x))
    (hc : ∀ x : M, c.top ((tilde.isoTop M).hom.hom x) =
      (tilde.isoTop P').hom.hom (unitValue (f ≫ g).hom w x))
    (hw : ∀ x : M, HEq (unitValue (f ≫ g).hom w x)
      (unitValue g.hom v (unitValue f.hom u x))) : HEq c (a.comp b) := by
  subst P'
  apply heq_of_eq
  apply tilde_ext _ _ h
  intro x
  rw [Transfer.comp_top, ConcreteCategory.comp_apply, ha, hb, hc, eq_of_heq (hw x)]

private theorem tilde_top {f : A ⟶ B} (T : TildeAffinePullbackSource f)
    {K : CochainComplex (ModuleCat.{u} A) ℤ} {K' : CochainComplex (ModuleCat.{u} B) ℤ}
    (a : ((ModuleCat.extendScalars f.hom).mapHomologicalComplex (.up ℤ)).obj K ⟶ K')
    (n : ℤ) (x : K.X n) :
    (Transfer.mk (Spec.map f) ((tildeCoefficientMap T a).f n)).top
        ((tilde.isoTop (K.X n)).hom.hom x) =
      (tilde.isoTop (K'.X n)).hom.hom (unitValue f.hom (a.f n) x) := by
  rw [Transfer.top_mk, tilde_coefficient_component, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  erw [tilde_unit_top A B f T (K.X n), tilde_map_top B _ _ (a.f n)]
  rfl

variable {J : AffineEtaleModuleSource O A} {J' : AffineEtaleModuleSource O B}
  {J'' : AffineEtaleModuleSource O D}

private def Normal (L : EtalePullbackSystem O) (J : AffineEtaleModuleSource O A)
    (J' : AffineEtaleModuleSource O B)
    (a : Transfer ((tilde.functor A).obj M) ((tilde.functor B).obj N))
    (α : (etaleModulePullback (L.ringed a.base)).obj (J.functor.obj M) ⟶ J'.functor.obj N) : Prop :=
  ∀ (U : (Spec A).Etale) (s : (J.functor.obj M).val.obj (op U)),
    ((J'.testIso ((etaleBaseChange a.base).obj U)).hom.app N).hom
      (((((etalePullPushAdjunction (L.ringed a.base)).homEquiv _ _ α).val.app (op U))).hom s) =
        (a.test U).top (((J.testIso U).hom.app M).hom s)

private theorem normal_of_source {f : A ⟶ B}
    {K : CochainComplex (ModuleCat.{u} A) ℤ} {K' : CochainComplex (ModuleCat.{u} B) ℤ}
    {a : ((pullback (Spec.map f)).mapHomologicalComplex (.up ℤ)).obj
      (((tilde.functor A).mapHomologicalComplex (.up ℤ)).obj K) ⟶
        ((tilde.functor B).mapHomologicalComplex (.up ℤ)).obj K'}
    (d : EtaleCoefficientMapSource L f J J' a) (n : ℤ) :
    Normal L J J' (M := K.X n) (N := K'.X n) (Transfer.mk (Spec.map f) (a.f n)) (d.map.f n) := by
  intro U s
  have h := d.normalized n U s
  erw [etale_mate_component] at h
  refine h.trans ?_
  dsimp only [Transfer.test, Transfer.square]
  rw [Transfer.top_mk, Scheme.Modules.Hom.comp_app]
  rfl

private theorem restriction_top {U V : (Spec D).Etale} (e : U ⟶ V) (M : ModuleCat.{u} D) :
    (Transfer.restrict ((tilde.functor D).obj M) e).top = zarEtaleRestriction D M e := by
  unfold Transfer.restrict
  rw [Transfer.top_mk]
  simp only [globalPullbackUnit, zarEtaleRestriction, Iso.trans_hom, NatTrans.comp_app,
    Category.assoc]

private theorem raw_of_mates (C : EtalePushforwardCoherence L) {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) {M : EtaleModules O Z} {N : EtaleModules O Y}
    {P : EtaleModules O X} (α : (etaleModulePullback (L.ringed g)).obj M ⟶ N)
    (β : (etaleModulePullback (L.ringed f)).obj N ⟶ P)
    (γ : (etaleModulePullback (L.ringed (f ≫ g))).obj M ⟶ P)
    (h : ∀ (U : Z.Etale) (s : M.val.obj (op U)),
      P.val.presheaf.map (((etaleBaseChangeComp f g).inv.app U).op)
        ((((etalePullPushAdjunction (L.ringed (f ≫ g))).homEquiv _ _ γ).val.app (op U)).hom s) =
      (((etalePullPushAdjunction (L.ringed f)).homEquiv _ _ β).val.app
        (op ((etaleBaseChange g).obj U))).hom
          ((((etalePullPushAdjunction (L.ringed g)).homEquiv _ _ α).val.app (op U)).hom s)) :
    γ = (etaleRawPullbackComp C f g).inv.app M ≫ (etaleModulePullback (L.ringed f)).map α ≫ β := by
  let i := etalePullPushAdjunction (L.ringed g)
  let j := etalePullPushAdjunction (L.ringed f)
  let k := etalePullPushAdjunction (L.ringed (f ≫ g))
  apply (k.homEquiv _ _).injective
  refine Eq.trans ?_ (mate_comp i j k (etaleRawPullbackComp C f g).inv (C.compIso f g).inv
    (Adjunction.conjugateEquiv_leftAdjointCompIso_inv i j k (C.compIso f g).symm) α β).symm
  apply (cancel_mono ((C.compIso f g).hom.app P)).mp
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]
  apply SheafOfModules.hom_ext
  ext U s
  exact (congrArg (fun m => m (((k.homEquiv _ _ γ).val.app U).hom s))
    (C.comp_eq f g P U.unop)).trans (h U.unop s)

private theorem test_top_comp
    (a : Transfer ((tilde.functor A).obj M) ((tilde.functor B).obj N))
    (b : Transfer ((tilde.functor B).obj N) ((tilde.functor D).obj P))
    (U : (Spec A).Etale) :
    ((a.comp b).test U).top ≫ zarEtaleRestriction D P
        ((etaleBaseChangeComp b.base a.base).inv.app U) =
      (a.test U).top ≫ (b.test ((etaleBaseChange a.base).obj U)).top := by
  have ht := congrArg Transfer.top (Transfer.test_comp a b U)
  rw [Transfer.comp_top, Transfer.comp_top, restriction_top] at ht
  exact ht

private theorem restrict_of_square {U V : (Spec D).Etale} (e : U ⟶ V)
    {I K : AddCommGrpCat.{u}} (a : I ⟶ K)
    (b : K ⟶ Γ((pullback U.hom).obj ((tilde.functor D).obj P), ⊤))
    (c : I ⟶ Γ((pullback V.hom).obj ((tilde.functor D).obj P), ⊤))
    (h : c ≫ zarEtaleRestriction D P e = a ≫ b) (s : I) (t : K)
    (x : (J''.functor.obj P).val.obj (op V)) (y : (J''.functor.obj P).val.obj (op U))
    (ha : t = a s) (hb : ((J''.testIso U).hom.app P).hom y = b t)
    (hc : ((J''.testIso V).hom.app P).hom x = c s) :
    (J''.functor.obj P).val.presheaf.map e.op x = y := by
  apply ((J''.testIso U).app P).toLinearEquiv.injective
  refine (congrArg (fun m => m x) (J''.testRestriction P e)).trans ?_
  change zarEtaleRestriction D P e (((J''.testIso V).hom.app P).hom x) =
    ((J''.testIso U).hom.app P).hom y
  rw [hc, hb, ha]
  exact ConcreteCategory.congr_hom h s

private theorem normal_comp (C : EtalePushforwardCoherence L)
    (a : Transfer ((tilde.functor A).obj M) ((tilde.functor B).obj N))
    (b : Transfer ((tilde.functor B).obj N) ((tilde.functor D).obj P))
    (c : Transfer ((tilde.functor A).obj M) ((tilde.functor D).obj P'))
    (hP : P' = P) (h : HEq c (a.comp b))
    (α : (etaleModulePullback (L.ringed a.base)).obj (J.functor.obj M) ⟶ J'.functor.obj N)
    (β : (etaleModulePullback (L.ringed b.base)).obj (J'.functor.obj N) ⟶ J''.functor.obj P)
    (γ : (etaleModulePullback (L.ringed c.base)).obj (J.functor.obj M) ⟶ J''.functor.obj P')
    (ha : Normal L J J' a α) (hb : Normal L J' J'' b β) (hc : Normal L J J'' c γ) :
    HEq γ ((etaleRawPullbackComp C b.base a.base).inv.app (J.functor.obj M) ≫
      (etaleModulePullback (L.ringed b.base)).map α ≫ β) := by
  subst P'
  cases eq_of_heq h
  apply heq_of_eq
  apply raw_of_mates C b.base a.base α β γ
  intro U s
  let V := (etaleBaseChange a.base).obj U
  let e := (etaleBaseChangeComp b.base a.base).inv.app U
  exact restrict_of_square (J'' := J'') (P := P) e _ _ _ (test_top_comp a b U)
    _ _ _ _ (ha U s) (hb V _) (hc U s)

end Affine

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {S : AffineScalarSystem N}
  {R : DGFrame k (oppositeCategory (scalarCategory k))} {r : ScalarFramePoint R}
  {P : StrictPerfectSystem N S} {Z : OrdinaryComplexSourceSystem r P O L}
  (D : CoefficientMapSystem Z) {A B C' : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C')
  (E : ((underivedModuliFunctor R P).obj A) _⦋0⦌)

private theorem vertex_comp :
    ((underivedModuliFunctor R P).map (f ≫ g)).app (op ⦋0⦌) E =
      ((underivedModuliFunctor R P).map g).app (op ⦋0⦌)
        (((underivedModuliFunctor R P).map f).app (op ⦋0⦌) E) := by
  rw [CategoryTheory.Functor.map_comp]
  rfl

private theorem restricted_comp {A B C : SAlg k} (f : A ⟶ B) (g : B ⟶ C) (x : P.functor.obj A) :
    (S.restriction A C (f ≫ g)).functor.obj
        ((P.realization C).obj ((P.functor.map (f ≫ g)).obj x)).obj =
      (S.restriction A B f).functor.obj ((S.restriction B C g).functor.obj
        ((P.realization C).obj ((P.functor.map g).obj ((P.functor.map f).obj x))).obj) := by
  have h : coefficientMap N (f ≫ g) = coefficientMap N f ≫ coefficientMap N g := by
    dsimp only [coefficientMap, coefficientCategory]
    rw [CategoryTheory.Functor.map_comp]
    rfl
  rw [(S.restriction A C (f ≫ g)).object_eq, (S.restriction A B f).object_eq,
    (S.restriction B C g).object_eq, h, P.functor.map_comp]
  apply DGFunctor.ext
  dsimp only [restrictModule]
  rw [← EnrichedFunctor.comp_assoc, ← EnrichedFunctor.op_comp]
  rfl

private theorem eval_congr {K K' J J' : CochainComplex (ModuleCat.{u} k) ℤ}
    (hk : K = K') (hj : J = J') {a : DGHom k 0 K J} {b : DGHom k 0 K' J'} (h : HEq a b)
    {n : ℤ} {x : K.X n} {y : K'.X n} (hx : HEq x y) :
    HEq (cochainEval k x 0 n (add_zero n) a) (cochainEval k y 0 n (add_zero n) b) := by
  subst K' J'
  rw [eq_of_heq h, eq_of_heq hx]

private theorem eval_comp {K J M : CochainComplex (ModuleCat.{u} k) ℤ}
    (a : DGHom k 0 K J) (b : DGHom k 0 J M) {n : ℤ} (x : K.X n) :
    cochainEval k x 0 n (add_zero n) (dgComp k a b rfl) =
      cochainEval k (cochainEval k x 0 n (add_zero n) a) 0 n (add_zero n) b := by
  rw [dgComp_linearHomComplex]
  simp only [mul_zero, Int.negOnePow_zero, one_smul, cochainEval_apply]
  rw [CochainComplex.HomComplex.Cochain.comp_v _ _ _ n n n (add_zero n) (add_zero n)]
  rfl

private theorem unit_eval (n : ℤ) (x : (vertexOrdinaryComplex r P A (Z.module A) E).X n) :
    HEq ((((Z.module B).underlyingIso.hom.app (vertexModule r P B
      (((underivedModuliFunctor R P).map f).app (op ⦋0⦌) E))).f n).hom
        (unitValue f.hom.toRingHom ((D.ordinary f E).map.f n) x))
      (cochainEval k ((((Z.module A).underlyingIso.hom.app (vertexModule r P A E)).f n).hom x)
        0 n (add_zero n) (DGFunctor.dgApp k
          (C := (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ) 0 (op PUnit.unit)
          (P.unit _ _ (ordinaryAlgebras.map f) (E.obj r.point)))) := by
  exact (heq_of_eq ((D.ordinary f E).unit_eq n x)).trans
    (restricted_value_hom_apply_heq k N S A B f _ n _)

private theorem unit_eval_comp {A B C : SAlg k} (f : A ⟶ B) (g : B ⟶ C) (x : P.functor.obj A)
    (n : ℤ) (y : (((P.realization A).obj x).obj.toEnrichedFunctor.obj (op PUnit.unit)).X n)
    (z : (((P.realization B).obj ((P.functor.map f).obj x)).obj.toEnrichedFunctor.obj
      (op PUnit.unit)).X n)
    (hz : HEq z (cochainEval k y 0 n (add_zero n) (DGFunctor.dgApp k
      (C := (coefficientCategory N A)ᵒᵖ) 0 (op PUnit.unit) (P.unit A B f x)))) :
    HEq (cochainEval k y 0 n (add_zero n) (DGFunctor.dgApp k
      (C := (coefficientCategory N A)ᵒᵖ) 0 (op PUnit.unit) (P.unit A C (f ≫ g) x)))
      (cochainEval k z 0 n (add_zero n) (DGFunctor.dgApp k
        (C := (coefficientCategory N B)ᵒᵖ) 0 (op PUnit.unit)
          (P.unit B C g ((P.functor.map f).obj x)))) := by
  have ht := restricted_comp (P := P) f g x
  have hu := dgApp_heq_of_heq k (coefficientCategory N A) _ _ _ ht _ _
    (P.unit_composition A B C f g x) (op PUnit.unit)
  rw [DGFunctor.dgApp_dgComp] at hu
  refine (eval_congr rfl (congrArg (fun M => M.toEnrichedFunctor.obj (op PUnit.unit)) ht)
    hu (HEq.refl y)).trans ?_
  rw [eval_comp]
  refine eval_congr ?_ ?_ ((S.restriction A B f).component_eq _ _ 0
    (P.unit B C g ((P.functor.map f).obj x)) (op PUnit.unit)) hz.symm
  · rw [(S.restriction A B f).object_eq]
    rfl
  · rw [(S.restriction A B f).object_eq]
    rfl

private theorem ordinary_comp (n : ℤ) (x : (vertexOrdinaryComplex r P A (Z.module A) E).X n) :
    HEq (unitValue (f ≫ g).hom.toRingHom ((D.ordinary (f ≫ g) E).map.f n) x)
      (unitValue g.hom.toRingHom
        ((D.ordinary g (((underivedModuliFunctor R P).map f).app (op ⦋0⦌) E)).map.f n)
        (unitValue f.hom.toRingHom ((D.ordinary f E).map.f n) x)) := by
  apply underlying_iso_heq_injective k N C' (Z.coefficient C') (Z.module C') _ _
    (congrArg (vertexModule r P C') (vertex_comp f g E)) n
  refine (unit_eval D (f ≫ g) E n x).trans (HEq.trans ?_
    (unit_eval D g (((underivedModuliFunctor R P).map f).app (op ⦋0⦌) E) n
      (unitValue f.hom.toRingHom ((D.ordinary f E).map.f n) x)).symm)
  exact unit_eval_comp (P := P) (ordinaryAlgebras.map f) (ordinaryAlgebras.map g)
    (E.obj r.point) n _ _ (unit_eval D f E n x)

private theorem cochain_heq {X : Type*} [Category* X] [Preadditive X]
    {K K' J J' : CochainComplex X ℤ} (hk : K = K') (hj : J = J')
    {a : K ⟶ J} {b : K' ⟶ J'} (h : ∀ n, HEq (a.f n) (b.f n)) : HEq a b := by
  subst K' J'
  exact heq_of_eq (HomologicalComplex.Hom.ext (funext fun n => eq_of_heq (h n)))

private theorem raw_comp (C : EtalePushforwardCoherence L)
    (h : ∀ (n : ℤ) (x : (vertexOrdinaryComplex r P A (Z.module A) E).X n),
      HEq (unitValue (f ≫ g).hom.toRingHom ((D.ordinary (f ≫ g) E).map.f n) x)
        (unitValue g.hom.toRingHom
          ((D.ordinary g (((underivedModuliFunctor R P).map f).app (op ⦋0⦌) E)).map.f n)
          (unitValue f.hom.toRingHom ((D.ordinary f E).map.f n) x))) :
    HEq (D.etale (f ≫ g) E).map
      ((etaleRawComplexComp C (Spec.map (CommRingCat.ofHom g.hom.toRingHom))
        (Spec.map (CommRingCat.ofHom f.hom.toRingHom))).inv.app
          (associatedEtaleComplex (Z.etale A) (vertexOrdinaryComplex r P A (Z.module A) E)) ≫
        ((etaleModulePullback (L.ringed
          (Spec.map (CommRingCat.ofHom g.hom.toRingHom)))).mapHomologicalComplex (.up ℤ)).map
            (D.etale f E).map ≫
        (D.etale g (((underivedModuliFunctor R P).map f).app (op ⦋0⦌) E)).map) := by
  let E' := ((underivedModuliFunctor R P).map f).app (op ⦋0⦌) E
  have hK := congrArg (vertexOrdinaryComplex r P C' (Z.module C')) (vertex_comp f g E)
  have hs := Spec.map_comp (CommRingCat.ofHom f.hom.toRingHom) (CommRingCat.ofHom g.hom.toRingHom)
  refine cochain_heq (congrArg (fun p =>
    ((etaleModulePullback (L.ringed p)).mapHomologicalComplex (.up ℤ)).obj
      (associatedEtaleComplex (Z.etale A) (vertexOrdinaryComplex r P A (Z.module A) E))) hs)
    (congrArg (associatedEtaleComplex (Z.etale C')) hK) ?_
  intro n
  have hn := congrArg (fun K => K.X n) hK
  have he := tilde_comp (f := CommRingCat.ofHom f.hom.toRingHom)
    (g := CommRingCat.ofHom g.hom.toRingHom) _ _ _ hs hn
    ((D.ordinary f E).map.f n) ((D.ordinary g E').map.f n) ((D.ordinary (f ≫ g) E).map.f n)
    (tilde_top (D.tilde f) (D.ordinary f E).map n)
    (tilde_top (D.tilde g) (D.ordinary g E').map n)
    (tilde_top (D.tilde (f ≫ g)) (D.ordinary (f ≫ g) E).map n) (h n)
  exact normal_comp C _ _ _ hn he _ _ _ (normal_of_source (D.etale f E) n)
    (normal_of_source (D.etale g E') n) (normal_of_source (D.etale (f ≫ g) E) n)

end

end ClassicalCoefficientComposition

open ClassicalCoefficientComposition

/--
Composite coefficients give the exact native derived composition mate and the two actual unit maps.
-/
public theorem classical_coefficient_family_composition (k : Type u) [CommRing k]
    (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N)
    (R : DGFrame k (oppositeCategory (scalarCategory k))) (r : ScalarFramePoint R)
    (P : StrictPerfectSystem N S) (O : ∀ X : Scheme.{u}, EtaleStructureSource X)
    (L : EtalePullbackSystem O) (Z : OrdinaryComplexSourceSystem r P O L)
    (D : CoefficientMapSystem Z)
    (C : EtalePushforwardCoherence L) (A B C' : CommAlgCat.{u} k) (f : A ⟶ B) (g : B ⟶ C')
    (H : EtaleCompositeDerivationSource C
      (Spec.map (CommRingCat.ofHom g.hom.toRingHom))
      (Spec.map (CommRingCat.ofHom f.hom.toRingHom)))
    (E : ((underivedModuliFunctor R P).obj A) _⦋0⦌) :
  HEq (coefficientFamilyMap D (f ≫ g) E)
    ((etaleDerivedComp H).hom.app
      (vertexEtaleDerived r P A (Z.module A) (Z.etale A) E) ≫
      (etaleDerivedPullback (L.derived (Spec.map (CommRingCat.ofHom g.hom.toRingHom)))).map
        (coefficientFamilyMap D f E) ≫
      coefficientFamilyMap D g (((underivedModuliFunctor R P).map f).app (op ⦋0⦌) E)) := by
  exact derived_comp H (Spec.map_comp (CommRingCat.ofHom f.hom.toRingHom)
    (CommRingCat.ofHom g.hom.toRingHom))
    (congrArg (fun E' => associatedEtaleComplex (Z.etale C')
      (vertexOrdinaryComplex r P C' (Z.module C') E')) (vertex_comp f g E))
    (D.etale f E).map (D.etale g (((underivedModuliFunctor R P).map f).app (op ⦋0⦌) E)).map
    (D.etale (f ≫ g) E).map (raw_comp D f g E C (ordinary_comp D f g E))
