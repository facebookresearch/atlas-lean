/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CategoricalSource.NerveEquivalence
public import MathlibExt.CategoryTheory.NativeDGNerveModels
import MathlibExt.CategoryTheory.DGSourceMore.CochainToSSetEdge
import MathlibExt.CategoryTheory.DGSourceMore.CochainToSSetRepresentable
import MathlibExt.CategoryTheory.DGSourceMore.CochainToSSetFibration
import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject

/-!
# The underlying category of the simplicial category of a differential graded category

Let `D` be a category enriched in cochain complexes of `k`-modules. The simplicial category
`DGSimplicial D` is obtained by applying the functor `MathlibExt.DGSource.cochainToSSet` to the Hom
complexes. This file shows that the underlying category of `D` is equivalent to the underlying
category of `DGSimplicial D` (`MathlibExt.DGSource.underlyingToDGSimplicial`), and describes
precomposition with the image of a morphism of `D`
(`MathlibExt.DGSource.dgSimplicialHom_whiskerRight`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public noncomputable section

open CategoryTheory MonoidalCategory EnrichedCategory Opposite Simplicial Limits
open MathlibExt.CategoryTheory.PerfectDGModuleModels MathlibExt.CategoryTheory.DGModelContracts
open CategoryTheory.SimplicialNerve HomologicalComplex

universe u w

namespace MathlibExt.DGSource

section lax
variable {V : Type*} [Category* V] [MonoidalCategory V] [BraidedCategory V] {W : Type*}
  [Category* W] [MonoidalCategory W] [BraidedCategory W] (T : V ⥤ W) [T.LaxMonoidal]

private lemma lax_braid_left {A B C : V} (h : 𝟙_ V ⟶ A) (m : A ⊗ B ⟶ C) :
    (λ_ (T.obj B)).inv ≫ (Functor.LaxMonoidal.ε T ≫ T.map h) ▷ T.obj B ≫
      (β_ (T.obj A) (T.obj B)).hom ≫ Functor.LaxMonoidal.μ T B A ≫ T.map ((β_ B A).hom ≫ m) =
        T.map ((λ_ B).inv ≫ h ▷ B ≫ m) := by
  rw [BraidedCategory.braiding_naturality_left_assoc, leftUnitor_inv_braiding_assoc,
    whiskerLeft_comp_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.LaxMonoidal.right_unitality_inv_assoc, ← T.map_comp, ← T.map_comp]
  congr 1
  rw [BraidedCategory.braiding_naturality_right_assoc, rightUnitor_inv_braiding_assoc]

private lemma lax_braid_right {A B C : V} (h : 𝟙_ V ⟶ B) (m : A ⊗ B ⟶ C) :
    (ρ_ (T.obj A)).inv ≫ T.obj A ◁ (Functor.LaxMonoidal.ε T ≫ T.map h) ≫
      (β_ (T.obj A) (T.obj B)).hom ≫ Functor.LaxMonoidal.μ T B A ≫ T.map ((β_ B A).hom ≫ m) =
        T.map ((ρ_ A).inv ≫ A ◁ h ≫ m) := by
  rw [BraidedCategory.braiding_naturality_right_assoc, rightUnitor_inv_braiding_assoc,
    comp_whiskerRight_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.left_unitality_inv_assoc, ← T.map_comp, ← T.map_comp]
  congr 1
  rw [BraidedCategory.braiding_naturality_left_assoc, leftUnitor_inv_braiding_assoc]

end lax

variable {k : Type u} [CommRing k] {D : Type w} [Category.{u} D]
  [EnrichedOrdinaryCategory (Cochains k) D]

variable (k) in
/- An object of `D` as an object of the simplicial category of `D`. -/
abbrev dgSimplicialObj (X : D) : DGSimplicial (k := k) D := ForgetEnrichment.of SSet.{u} (op (op X))

variable (k) in
/- The morphism of the simplicial category of `D` given by a morphism of `D`. -/
@[expose]
def dgSimplicialHom {X Y : D} (f : X ⟶ Y) : dgSimplicialObj k X ⟶ dgSimplicialObj k Y :=
  ForgetEnrichment.homOf SSet.{u} (Functor.LaxMonoidal.ε (cochainToSSet k) ≫
    (cochainToSSet k).map (eHomEquiv (Cochains k) f))

private lemma eHomEquiv_dgSimplicialHom {X Y : D} (f : X ⟶ Y) :
    eHomEquiv SSet.{u} (dgSimplicialHom k f) = Functor.LaxMonoidal.ε (cochainToSSet k) ≫
      (cochainToSSet k).map (eHomEquiv (Cochains k) f) :=
  rfl

lemma dgSimplicialHom_whiskerRight {X Y : D} (f : X ⟶ Y) (Z : D) :
    eHomWhiskerRight SSet.{u} (dgSimplicialHom k f) (dgSimplicialObj k Z) =
      (cochainToSSet k).map (eHomWhiskerRight (Cochains k) f Z) :=
  lax_braid_left (cochainToSSet k) (eHomEquiv (Cochains k) f) (eComp (Cochains k) X Y Z)

private lemma dgSimplicialHom_whiskerLeft (X : D) {Y Z : D} (f : Y ⟶ Z) :
    eHomWhiskerLeft SSet.{u} (dgSimplicialObj k X) (dgSimplicialHom k f) =
      (cochainToSSet k).map (eHomWhiskerLeft (Cochains k) X f) :=
  lax_braid_right (cochainToSSet k) (eHomEquiv (Cochains k) f) (eComp (Cochains k) X Y Z)

section zero
open AlgebraicTopology.DoldKan SimplicialObject ComplexShape HomologicalComplex

/- The cocycles of degree zero of a cochain complex of modules. -/
abbrev ZeroCocycles (K : Cochains k) : Type u :=
  {c : K.X (-((0 : ℕ) : ℤ)) // K.d (-((0 : ℕ) : ℤ)) 1 c = 0}

private lemma exists_zeroEquiv :
    ∃ e : ∀ K : Cochains k, ZeroCocycles K ≃ ((cochainToSSet k).obj K) _⦋0⦌,
      ∀ {K L : Cochains k} (φ : K ⟶ L) (c : K.X (-((0 : ℕ) : ℤ)))
        (hc : K.d (-((0 : ℕ) : ℤ)) 1 c = 0) (hc' : L.d (-((0 : ℕ) : ℤ)) 1 (φ.f _ c) = 0),
          ((cochainToSSet k).map φ).app (op ⦋0⦌) (e K ⟨c, hc⟩) = e L ⟨φ.f _ c, hc'⟩ := by
  rw [cochainToSSet_eq]
  let e₁ (K : Cochains k) := Equiv.ofBijective (fun c : (K.truncLE' embeddingDownNat).X 0 =>
    (⟨K.truncLE'ToX 0 c, ConcreteCategory.congr_hom (CochainComplex.truncLE'ToX_zero_d K 1) c⟩ :
      ZeroCocycles K))
    ⟨fun _ _ h => (ModuleCat.mono_iff_injective _).mp inferInstance (congrArg Subtype.val h),
      fun c => (truncLE'ToX_zero_lift K c.1 c.2).imp fun _ h => Subtype.ext h⟩
  refine ⟨fun K => (e₁ K).symm.trans
    (Equiv.ofBijective _ (Γ₀_ι_zero_bijective (K.truncLE' embeddingDownNat))),
    fun {K L} φ c hc hc' => ?_⟩
  obtain ⟨c, rfl⟩ := truncLE'ToX_zero_lift K c hc
  have h₁ : (e₁ K).symm ⟨K.truncLE'ToX 0 c, hc⟩ = c := Equiv.ofBijective_symm_apply_apply _ _ c
  have h₂ : (e₁ L).symm ⟨φ.f _ (K.truncLE'ToX 0 c), hc'⟩ =
      (truncLE'Map φ embeddingDownNat).f 0 c := by
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext
      (ConcreteCategory.congr_hom (CochainComplex.truncLE'Map_f_truncLE'ToX φ 0) c).symm
  rw [Equiv.trans_apply, Equiv.trans_apply, h₁, h₂]
  exact ConcreteCategory.congr_hom ((Γ₀'.map (truncLE'Map φ embeddingDownNat)).comm 0) c

/- The bijection between the cocycles of degree zero of a cochain complex and the vertices of its
simplicial set. -/
private def zeroEquiv (K : Cochains k) : ZeroCocycles K ≃ ((cochainToSSet k).obj K) _⦋0⦌ :=
  exists_zeroEquiv.choose K

private lemma zeroEquiv_map {K L : Cochains k} (φ : K ⟶ L) (c : K.X (-((0 : ℕ) : ℤ)))
    (hc : K.d (-((0 : ℕ) : ℤ)) 1 c = 0) (hc' : L.d (-((0 : ℕ) : ℤ)) 1 (φ.f _ c) = 0) :
    ((cochainToSSet k).map φ).app (op ⦋0⦌) (zeroEquiv K ⟨c, hc⟩) = zeroEquiv L ⟨φ.f _ c, hc'⟩ :=
  exists_zeroEquiv.choose_spec φ c hc hc'

variable (k) in
/- The element `1` of the unit complex. -/
@[expose]
def unitElement : (𝟙_ (Cochains k)).X 0 :=
  (singleObjXSelf (up ℤ) 0 (𝟙_ (ModuleCat.{u} k))).inv (1 : k)

private lemma unitElement_d : (𝟙_ (Cochains k)).d 0 1 (unitElement k) = 0 := by
  have : (𝟙_ (Cochains k)).d 0 1 = 0 := single_obj_d _ _ _ _ _
  rw [this]; rfl

private lemma existsUnique_unitElement (K : Cochains k) (c : K.X 0) (hc : K.d 0 1 c = 0) :
    ∃! h : 𝟙_ (Cochains k) ⟶ K, h.f 0 (unitElement k) = c := by
  let φ : 𝟙_ (ModuleCat.{u} k) ⟶ K.X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ c)
  have hφ : ∀ j, (up ℤ).Rel 0 j → φ ≫ K.d 0 j = 0 := by
    rintro j hj
    obtain rfl : 0 + 1 = j := hj
    ext
    change K.d 0 1 ((1 : k) • c) = 0
    rw [one_smul, hc]
  refine ⟨mkHomFromSingle φ hφ, ?_, fun h hh => ?_⟩
  · dsimp only
    rw [mkHomFromSingle_f]
    exact (ConcreteCategory.congr_hom (show (singleObjXSelf (up ℤ) 0 (𝟙_ (ModuleCat.{u} k))).inv ≫
      (singleObjXSelf (up ℤ) 0 (𝟙_ (ModuleCat.{u} k))).hom ≫ φ = φ by rw [Iso.inv_hom_id_assoc])
        (1 : k)).trans (one_smul k c)
  · refine from_single_hom_ext ?_
    rw [← cancel_epi (singleObjXSelf (up ℤ) 0 (𝟙_ (ModuleCat.{u} k))).inv, mkHomFromSingle_f,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    ext
    change h.f 0 (unitElement k) = (1 : k) • c
    rw [hh, one_smul]

private lemma unitElement_hom_d {K : Cochains k} (h : 𝟙_ (Cochains k) ⟶ K) :
    K.d 0 1 (h.f 0 (unitElement k)) = 0 := by
  rw [← ConcreteCategory.comp_apply, h.comm, ConcreteCategory.comp_apply, unitElement_d, map_zero]

end zero

section full

lemma eHomEquiv_comp_whiskerRight {V : Type*} [Category* V] [MonoidalCategory V] {C : Type*}
    [Category* C] [EnrichedOrdinaryCategory V C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv V (f ≫ g) = eHomEquiv V g ≫ eHomWhiskerRight V f Z := by
  rw [eHomEquiv_comp, eHomWhiskerRight, leftUnitor_inv_naturality_assoc, ← Category.assoc (_ ◁ _),
    whisker_exchange, tensorHom_def]

private lemma eHomEquiv_comp_whiskerLeft {V : Type*} [Category* V] [MonoidalCategory V] {C : Type*}
    [Category* C] [EnrichedOrdinaryCategory V C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv V (f ≫ g) = eHomEquiv V f ≫ eHomWhiskerLeft V X g := by
  rw [eHomEquiv_comp, eHomWhiskerLeft, rightUnitor_inv_naturality_assoc, ← Category.assoc (_ ▷ _),
    ← whisker_exchange, tensorHom_def', unitors_inv_equal]

/- The vertex of the mapping simplicial set given by a morphism of a simplicial category. -/
private def homVertex {C : Type w} [Category.{u} C] [SimplicialCategory C] {X Y : C} (f : X ⟶ Y) :
    (X ⟶[SSet.{u}] Y) _⦋0⦌ := (eHomEquiv SSet f).app (op ⦋0⦌) PUnit.unit

private lemma homVertex_injective {C : Type w} [Category.{u} C] [SimplicialCategory C] {X Y : C}
    {f g : X ⟶ Y} (h : homVertex f = homVertex g) : f = g := by
  apply (eHomEquiv SSet).injective
  exact (SSet.unitHomEquiv _).injective h

private lemma exists_homVertex {C : Type w} [Category.{u} C] [SimplicialCategory C] {X Y : C}
    (v : (X ⟶[SSet.{u}] Y) _⦋0⦌) : ∃ f : X ⟶ Y, homVertex f = v :=
  ⟨(eHomEquiv SSet).symm ((SSet.unitHomEquiv _).symm v), by
    rw [homVertex, Equiv.apply_symm_apply]
    exact (SSet.unitHomEquiv _).apply_symm_apply v⟩

private lemma homVertex_comp_right {C : Type w} [Category.{u} C] [SimplicialCategory C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    homVertex (f ≫ g) = (eHomWhiskerRight SSet f Z).app _ (homVertex g) := by
  rw [homVertex, eHomEquiv_comp_whiskerRight]; rfl

private lemma homVertex_comp_left {C : Type w} [Category.{u} C] [SimplicialCategory C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    homVertex (f ≫ g) = (eHomWhiskerLeft SSet X g).app _ (homVertex f) := by
  rw [homVertex, eHomEquiv_comp_whiskerLeft]; rfl

/- The cocycle of degree zero of the Hom complex given by a morphism of `D`. -/
@[expose]
def zeroCocycle {X Y : D} (f : X ⟶ Y) : ZeroCocycles (X ⟶[Cochains k] Y) :=
  ⟨(eHomEquiv (Cochains k) f).f 0 (unitElement k), by exact unitElement_hom_d _⟩

lemma zeroCocycle_bijective (X Y : D) :
    Function.Bijective (zeroCocycle (k := k) : (X ⟶ Y) → _) := by
  constructor
  · intro f g h
    apply (eHomEquiv (Cochains k)).injective
    exact (existsUnique_unitElement _ _ (unitElement_hom_d (eHomEquiv (Cochains k) g))).unique
      (congrArg Subtype.val h) rfl
  · rintro ⟨c, hc⟩
    obtain ⟨h, hh, -⟩ := existsUnique_unitElement _ c hc
    exact ⟨(eHomEquiv (Cochains k)).symm h, Subtype.ext (by
      change (eHomEquiv (Cochains k) ((eHomEquiv (Cochains k)).symm h)).f 0 _ = c
      rw [Equiv.apply_symm_apply]; exact hh)⟩

variable (k) in
/- The endomorphism in the simplicial category of `D` given by the cocycle of `𝟙 X`. -/
private def idCocycleHom (X : D) : dgSimplicialObj k X ⟶ dgSimplicialObj k X :=
  (exists_homVertex (X := dgSimplicialObj k X) (Y := dgSimplicialObj k X)
    (zeroEquiv (X ⟶[Cochains k] X) (zeroCocycle (𝟙 X)))).choose

private lemma homVertex_idCocycleHom (X : D) :
    homVertex (idCocycleHom k X) = zeroEquiv (X ⟶[Cochains k] X) (zeroCocycle (𝟙 X)) :=
  (exists_homVertex (X := dgSimplicialObj k X) (Y := dgSimplicialObj k X)
    (zeroEquiv (X ⟶[Cochains k] X) (zeroCocycle (𝟙 X)))).choose_spec

private lemma homVertex_dgSimplicialHom_idCocycleHom {X Y : D} (f : X ⟶ Y) :
    homVertex (dgSimplicialHom k f ≫ idCocycleHom k Y) = zeroEquiv _ (zeroCocycle f) := by
  rw [homVertex_comp_right, dgSimplicialHom_whiskerRight, homVertex_idCocycleHom]
  have e : (zeroCocycle (k := k) f).1 =
      (eHomWhiskerRight (Cochains k) f Y).f _ (zeroCocycle (k := k) (𝟙 Y)).1 := by
    have := eHomEquiv_comp_whiskerRight (V := Cochains k) f (𝟙 Y)
    rw [Category.comp_id] at this
    exact congrArg (fun h : 𝟙_ (Cochains k) ⟶ _ => h.f 0 (unitElement k)) this
  refine (zeroEquiv_map _ _ _ (e ▸ (zeroCocycle (k := k) f).2)).trans
    (congrArg _ (Subtype.ext e.symm))

private lemma homVertex_idCocycleHom_dgSimplicialHom {X Y : D} (f : X ⟶ Y) :
    homVertex (idCocycleHom k X ≫ dgSimplicialHom k f) = zeroEquiv _ (zeroCocycle f) := by
  rw [homVertex_comp_left, dgSimplicialHom_whiskerLeft, homVertex_idCocycleHom]
  have e : (zeroCocycle (k := k) f).1 =
      (eHomWhiskerLeft (Cochains k) X f).f _ (zeroCocycle (k := k) (𝟙 X)).1 := by
    have := eHomEquiv_comp_whiskerLeft (V := Cochains k) (𝟙 X) f
    rw [Category.id_comp] at this
    exact congrArg (fun h : 𝟙_ (Cochains k) ⟶ _ => h.f 0 (unitElement k)) this
  refine (zeroEquiv_map _ _ _ (e ▸ (zeroCocycle (k := k) f).2)).trans
    (congrArg _ (Subtype.ext e.symm))

private lemma dgSimplicialHom_idCocycleHom_comm {X Y : D} (f : X ⟶ Y) :
    dgSimplicialHom k f ≫ idCocycleHom k Y = idCocycleHom k X ≫ dgSimplicialHom k f :=
  homVertex_injective ((homVertex_dgSimplicialHom_idCocycleHom f).trans
    (homVertex_idCocycleHom_dgSimplicialHom f).symm)

private lemma exists_dgSimplicialHom_idCocycleHom {X Y : D}
    (g : dgSimplicialObj k X ⟶ dgSimplicialObj k Y) :
    ∃ f : X ⟶ Y, g = dgSimplicialHom k f ≫ idCocycleHom k Y := by
  obtain ⟨c, hc⟩ := (zeroEquiv (X ⟶[Cochains k] Y)).surjective (homVertex g)
  obtain ⟨f, rfl⟩ := (zeroCocycle_bijective X Y).2 c
  exact ⟨f, homVertex_injective (hc.symm.trans (homVertex_dgSimplicialHom_idCocycleHom f).symm)⟩

lemma dgSimplicialHom_bijective (X Y : D) :
    Function.Bijective (dgSimplicialHom k : (X ⟶ Y) → _) := by
  obtain ⟨e, he⟩ := exists_dgSimplicialHom_idCocycleHom (𝟙 (dgSimplicialObj k Y))
  have he' : idCocycleHom k Y ≫ dgSimplicialHom k e = 𝟙 _ := by
    rw [← dgSimplicialHom_idCocycleHom_comm, ← he]
  constructor
  · intro f g h
    apply (zeroCocycle_bijective (k := k) X Y).1
    apply (zeroEquiv (X ⟶[Cochains k] Y)).injective
    rw [← homVertex_dgSimplicialHom_idCocycleHom, ← homVertex_dgSimplicialHom_idCocycleHom, h]
  · intro g
    obtain ⟨f, hf⟩ := exists_dgSimplicialHom_idCocycleHom (g ≫ idCocycleHom k Y)
    refine ⟨f, ?_⟩
    have := congrArg (· ≫ dgSimplicialHom k e) hf
    simp only [Category.assoc, he', Category.comp_id] at this
    exact this.symm

lemma homHomotopic_dgSimplicialHom {X Y : D} {f g : X ⟶ Y} (b : (X ⟶[Cochains k] Y).X (-1))
    (hb : (X ⟶[Cochains k] Y).d (-1) 0 b = (zeroCocycle g).1 - (zeroCocycle f).1) :
    HomHomotopic (dgSimplicialHom k f) (dgSimplicialHom k g) := by
  refine nonempty_edge_cochainToSSet (eHomEquiv (Cochains k) f) (eHomEquiv (Cochains k) g)
    (fun z => ?_) (SSet.unitHomEquiv _ (Functor.LaxMonoidal.ε (cochainToSSet k)))
  let ι := singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{u} k))
  obtain ⟨r, rfl⟩ : ∃ r : k, z = r • unitElement k := by
    let r : k := ι.hom z
    refine ⟨r, (ConcreteCategory.congr_hom ι.hom_inv_id z).symm.trans ?_⟩
    exact (congrArg ι.inv.hom (mul_one r).symm).trans (map_smul ι.inv.hom r (1 : k))
  exact ⟨r • b, by rw [map_smul, map_smul, map_smul, hb, smul_sub]; rfl⟩

variable (k D) in
/- The functor from the underlying category of `D` to the underlying category of the simplicial
category of `D`. -/
@[expose]
def underlyingToDGSimplicial : D ⥤ DGSimplicial (k := k) D where
  obj X := dgSimplicialObj k X
  map f := dgSimplicialHom k f
  map_id X := by
    apply (eHomEquiv SSet).injective
    rw [eHomEquiv_dgSimplicialHom, eHomEquiv_id, eHomEquiv_id]
    rfl
  map_comp f g := by
    apply (eHomEquiv SSet).injective
    rw [eHomEquiv_dgSimplicialHom, eHomEquiv_comp_whiskerRight, eHomEquiv_comp_whiskerRight,
      dgSimplicialHom_whiskerRight, eHomEquiv_dgSimplicialHom, Functor.map_comp, Category.assoc]

instance faithful_underlyingToDGSimplicial : (underlyingToDGSimplicial k D).Faithful where
  map_injective h := (dgSimplicialHom_bijective _ _).1 h

instance full_underlyingToDGSimplicial : (underlyingToDGSimplicial k D).Full where
  map_surjective g := (dgSimplicialHom_bijective _ _).2 g

instance essSurj_underlyingToDGSimplicial : (underlyingToDGSimplicial k D).EssSurj where
  mem_essImage Y := ⟨(ForgetEnrichment.to SSet.{u} Y).unop.unop, ⟨Iso.refl _⟩⟩

instance isEquivalence_underlyingToDGSimplicial : (underlyingToDGSimplicial k D).IsEquivalence where

end full

end MathlibExt.DGSource
