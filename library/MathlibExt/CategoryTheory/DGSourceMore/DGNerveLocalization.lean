/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CategoricalSource.NerveBasic
public import MathlibExt.AlgebraicTopology.QuasicategoricalModels
public import MathlibExt.CategoryTheory.DGSourceMore.DGSimplicialUnderlying
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import MathlibExt.AlgebraicTopology.CategoricalSource.ConeLift
import MathlibExt.AlgebraicTopology.CategoricalSource.NerveCocones
import MathlibExt.AlgebraicTopology.CategoricalSource.NerveEquivalence
import MathlibExt.AlgebraicTopology.CategoricalSource.NerveLift
import MathlibExt.CategoryTheory.DGSourceMore.CochainRepresentable
import MathlibExt.CategoryTheory.DGSourceMore.CochainToSSetFibration
import MathlibExt.CategoryTheory.DGSourceMore.CochainToSSetRepresentable

/-!
# The differential graded nerve of the category of cochain complexes

Let `A` be a preadditive category, and consider an enrichment of the category of cochain complexes
in `A` in cochain complexes of `k`-modules, whose Hom complexes are the complexes of cochains
(`MathlibExt.DGSource.IsCochainEnrichment`). The map from the nerve of the category of cochain
complexes to its differential graded nerve has the following properties:

* it sends homotopy equivalences to equivalences
  (`MathlibExt.DGSource.isEquivalenceEdge_of_homotopyEquivalences`);
* if `A` has binary biproducts and the category of cochain complexes has products and equalizers,
  then every map from the nerve to a quasicategory which sends homotopy equivalences to equivalences
  extends to the differential graded nerve, also relatively to inner fibrations of quasicategories
  (`MathlibExt.DGSource.exists_lift_dgNerve`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory MonoidalCategory EnrichedCategory Opposite Simplicial Limits HomologicalComplex
open CategoryTheory.SimplicialNerve MathlibExt.CategoricalSource.HornThickening
open MathlibExt.CategoryTheory.PerfectDGModuleModels MathlibExt.CategoryTheory.DGModelContracts
open HomotopicalAlgebra SSet.modelCategoryQuillen

universe u w

namespace MathlibExt.DGSource

variable {k : Type u} [CommRing k] {D : Type w} [Category.{u} D]
  [EnrichedOrdinaryCategory (Cochains k) D]

private lemma eHomWhiskerRight_f {X Y : D} (f : X ⟶ Y) (Z : D) (n : ℤ) (c : DGHom k n Y Z) :
    (eHomWhiskerRight (Cochains k) f Z).f n c =
      dgComp k (p := 0) (X := X) (zeroCocycle (k := k) f).1 c (zero_add n) := by
  rw [eHomWhiskerRight, HomologicalComplex.comp_f, HomologicalComplex.comp_f, leftUnitor_inv_f,
    HomologicalComplex.leftUnitor'_inv, Category.assoc, Category.assoc, ι_whiskerRight_assoc]
  refine Eq.trans ?_ (dgCompMap_tmul k (zero_add n) _ c)
  rw [dgCompMap_def]
  rfl

variable (k) in
/- For every object `x` of `D` and every `n > 0`, the functor sending `y` to the term of degree
`-n` of the Hom complex from `y` to `x` is representable. -/
private def DegreewiseRepresentable (D : Type w) [Category.{u} D]
    [EnrichedOrdinaryCategory (Cochains k) D] : Prop :=
  ∀ (x : D) (n : ℕ), 0 < n → ∃ (r : D) (ω : (r ⟶[Cochains k] x).X (-(n : ℤ))),
    ∀ (y : D) (c : (y ⟶[Cochains k] x).X (-(n : ℤ))), ∃! f : y ⟶ r,
      (eHomWhiskerRight (Cochains k) f x).f (-(n : ℤ)) ω = c

private lemma levelwiseRepresentable_dgSimplicial [HasFiniteProducts D]
    (hD : DegreewiseRepresentable k D) : LevelwiseRepresentable (DGSimplicial (k := k) D) := by
  intro x' q
  let x : D := (ForgetEnrichment.to SSet.{u} x').unop.unop
  obtain ⟨r, ω, h⟩ := exists_universal_cochainToSSet ((eHomFunctor (Cochains k) D).flip.obj x)
    ⟨x, (zeroCocycle (k := k) (𝟙 x)).1, (zeroCocycle (k := k) (𝟙 x)).2, fun y c hc => by
      have e (f : y ⟶ x) : (zeroCocycle (k := k) f).1 =
          (eHomWhiskerRight (Cochains k) f x).f _ (zeroCocycle (k := k) (𝟙 x)).1 := by
        have := eHomEquiv_comp_whiskerRight (V := Cochains k) f (𝟙 x)
        rw [Category.comp_id] at this
        exact congrArg (fun h : 𝟙_ (Cochains k) ⟶ _ => h.f 0 (unitElement k)) this
      obtain ⟨f, hf⟩ := (zeroCocycle_bijective (k := k) y x).2 ⟨c, hc⟩
      refine ⟨f, (e f).symm.trans (congrArg Subtype.val hf), fun f' hf' => ?_⟩
      apply (zeroCocycle_bijective (k := k) y x).1
      exact (Subtype.ext ((e f').trans hf') : zeroCocycle (k := k) f' = ⟨c, hc⟩).trans hf.symm⟩
    (hD x) q
  refine ⟨dgSimplicialObj k r, ⟨dgSimplicialObj k r, x', ω⟩, rfl, rfl, fun y' a h₁ h₂ => ?_⟩
  obtain ⟨a₁, a₂, s⟩ := a
  obtain rfl : a₁ = y' := h₁
  obtain rfl : a₂ = x' := h₂
  let y : D := (ForgetEnrichment.to SSet.{u} a₁).unop.unop
  obtain ⟨f, hf, hf'⟩ := h y s
  have key (f : y ⟶ r) : Arr.comp (homArr (dgSimplicialHom k f) q) ⟨dgSimplicialObj k r, a₂, ω⟩ =
      ⟨dgSimplicialObj k y, a₂,
        ((cochainToSSet k).map (eHomWhiskerRight (Cochains k) f x)).app q ω⟩ := by
    rw [← whiskerRight_arr (dgSimplicialHom k f) (x := a₂) ω]
    exact congrArg (fun t => (⟨dgSimplicialObj k y, a₂, t⟩ : Arr (DGSimplicial (k := k) D) q))
      (congrArg (fun g => g.app q ω) (dgSimplicialHom_whiskerRight f x))
  refine ⟨dgSimplicialHom k f, (key f).trans (congrArg (fun t =>
    (⟨dgSimplicialObj k y, a₂, t⟩ : Arr (DGSimplicial (k := k) D) q)) hf), fun g hg => ?_⟩
  obtain ⟨f', rfl⟩ := (dgSimplicialHom_bijective (k := k) y r).2 g
  refine congrArg _ (hf' f' ?_)
  exact Arr.mk_injective ((key f').symm.trans hg)

variable (k D) in
/- The strict inverse of the functor `underlyingToDGSimplicial k D`. -/
private noncomputable def dgSimplicialToUnderlying : DGSimplicial (k := k) D ⥤ D where
  obj Z := (ForgetEnrichment.to SSet.{u} Z).unop.unop
  map {X Y} g := (underlyingToDGSimplicial k D).preimage
    (X := (ForgetEnrichment.to SSet.{u} X).unop.unop)
    (Y := (ForgetEnrichment.to SSet.{u} Y).unop.unop) g
  map_id X := (underlyingToDGSimplicial k D).map_injective (by
    rw [Functor.map_preimage, CategoryTheory.Functor.map_id]; rfl)
  map_comp f g := (underlyingToDGSimplicial k D).map_injective (by
    rw [Functor.map_preimage, Functor.map_comp, Functor.map_preimage, Functor.map_preimage])

private lemma underlyingToDGSimplicial_comp_dgSimplicialToUnderlying :
    underlyingToDGSimplicial k D ⋙ dgSimplicialToUnderlying k D = 𝟭 D :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => by
    refine (((underlyingToDGSimplicial k D).preimage_map f).trans ?_)
    simp

private lemma dgSimplicialToUnderlying_comp_underlyingToDGSimplicial :
    dgSimplicialToUnderlying k D ⋙ underlyingToDGSimplicial k D = 𝟭 (DGSimplicial (k := k) D) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => by
    refine (((underlyingToDGSimplicial k D).map_preimage
      (X := (ForgetEnrichment.to SSet.{u} X).unop.unop)
      (Y := (ForgetEnrichment.to SSet.{u} Y).unop.unop) f).trans ?_)
    simp

private lemma dgSimplicialHom_dgSimplicialToUnderlying {X Y : DGSimplicial (k := k) D} (f : X ⟶ Y) :
    dgSimplicialHom k ((dgSimplicialToUnderlying k D).map f) = f :=
  (underlyingToDGSimplicial k D).map_preimage (X := (ForgetEnrichment.to SSet.{u} X).unop.unop)
    (Y := (ForgetEnrichment.to SSet.{u} Y).unop.unop) f

private lemma dgSimplicialHom_comp {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    dgSimplicialHom k (f ≫ g) = dgSimplicialHom k f ≫ dgSimplicialHom k g :=
  (underlyingToDGSimplicial k D).map_comp f g

private lemma inducesFibrations_dgSimplicialHom {X Y : D} (f : X ⟶ Y)
    (h : ∀ (x : D) (n : ℤ), Function.Surjective ((eHomWhiskerRight (Cochains k) f x).f n)) :
    InducesFibrations (dgSimplicialHom k f) := by
  intro x'
  let x : D := (ForgetEnrichment.to SSet.{u} x').unop.unop
  change fibrations _ (eHomWhiskerRight SSet.{u} (dgSimplicialHom k f) (dgSimplicialObj k x))
  rw [dgSimplicialHom_whiskerRight]
  exact fibrations_cochainToSSet _ (h x)

section cochains
open CochainComplex.HomComplex CochainComplex

attribute [-instance] linearHomComplexEnrichedCategory

variable {A : Type w} [Category.{u} A] [Preadditive A]

private lemma dgComp_ofHom [Linear k A] {F G K : CochainComplex A ℤ} (f : F ⟶ G) (n : ℤ)
    (c : Cochain G K n) :
    letI : DGCategory k (CochainComplex A ℤ) := linearHomComplexEnrichedCategory (R := k)
    (dgComp k (p := 0) (X := F) (Y := G) (Z := K) (Cochain.ofHom f : ModuleCat.of k (Cochain F G 0))
      (c : ModuleCat.of k (Cochain G K n)) (zero_add n) : ModuleCat.of k (Cochain F K n)) =
        (Cochain.ofHom f).comp c (zero_add n) := by
  let : DGCategory k (CochainComplex A ℤ) := linearHomComplexEnrichedCategory (R := k)
  refine (dgComp_linearHomComplex k _ _ _).trans ?_
  rw [zero_mul, Int.negOnePow_zero, one_smul]

variable (k A) in
/- An enrichment of the category of cochain complexes in `A` in cochain complexes of `k`-modules
satisfies this condition if there are bijections between the terms of its Hom complexes and the
groups of cochains, compatible with precomposition by morphisms, and if the cocycles of degree zero
given by two homotopic morphisms differ by a coboundary. -/
structure IsCochainEnrichment [EnrichedOrdinaryCategory (Cochains k) (CochainComplex A ℤ)] :
    Prop where
  exists_equiv :
    ∃ e : ∀ (y x : CochainComplex A ℤ) (n : ℤ), (y ⟶[Cochains k] x).X n ≃ Cochain y x n,
      ∀ (y y' x : CochainComplex A ℤ) (n : ℤ) (f : y ⟶ y') (c : (y' ⟶[Cochains k] x).X n),
        e y x n ((eHomWhiskerRight (Cochains k) f x).f n c) =
          (Cochain.ofHom f).comp (e y' x n c) (zero_add n)
  exists_boundary : ∀ {y x : CochainComplex A ℤ} {f g : y ⟶ x}, Homotopy g f →
    ∃ b : (y ⟶[Cochains k] x).X (-1),
      (y ⟶[Cochains k] x).d (-1) 0 b = (zeroCocycle g).1 - (zeroCocycle f).1

lemma isCochainEnrichment_of_eq [Linear k A]
    (o : EnrichedOrdinaryCategory (Cochains k) (CochainComplex A ℤ))
    (ho : o.toEnrichedCategory = linearHomComplexEnrichedCategory (R := k))
    (e₀ : (𝟙_ (Cochains k)).X 0 ≅ ModuleCat.of k k)
    (hu : ∀ (F G : CochainComplex A ℤ) (f : F ⟶ G) (r : k),
      (((eHomEquiv (Cochains k) f ≫ eqToHom (congrArg (fun E => E.Hom F G) ho)).f 0).hom)
        (e₀.inv.hom r) = r • Cochain.ofHom f) : IsCochainEnrichment k A := by
  revert ho hu
  rcases o with @⟨E, h₁, h₂, h₃⟩
  intro (ho : E = _)
  subst ho
  intro hu
  let E : EnrichedCategory (Cochains k) (CochainComplex A ℤ) :=
    linearHomComplexEnrichedCategory (R := k)
  let o : EnrichedOrdinaryCategory (Cochains k) (CochainComplex A ℤ) :=
    { toEnrichedCategory := E, homEquiv := h₁, homEquiv_id := h₂, homEquiv_comp := h₃ }
  have hu' (F G : CochainComplex A ℤ) (f : F ⟶ G) (r : k) :
      ((eHomEquiv (Cochains k) f).f 0 (e₀.inv r) : ModuleCat.of k (Cochain F G 0)) =
        r • Cochain.ofHom f := by
    have := hu F G f r
    rw [eqToHom_refl, Category.comp_id] at this
    exact this
  let s : k := e₀.hom (unitElement k)
  have hs : e₀.inv s = unitElement k := ConcreteCategory.congr_hom e₀.hom_inv_id (unitElement k)
  have hc (F G : CochainComplex A ℤ) (f : F ⟶ G) :
      ((zeroCocycle (k := k) f).1 : ModuleCat.of k (Cochain F G 0)) = s • Cochain.ofHom f := by
    rw [← hu' F G f s, hs]
    rfl
  have hid (F : CochainComplex A ℤ) : s • Cochain.ofHom (𝟙 F) = Cochain.ofHom (𝟙 F) := by
    rw [← hc]
    refine Eq.trans ?_ (dgId_linearHomComplex k F)
    refine Eq.trans ?_ (dgId_def k F).symm
    exact congrArg (fun h : 𝟙_ (Cochains k) ⟶ _ => h.f 0 (unitElement k)) (h₂ F)
  have hof (F G : CochainComplex A ℤ) (f : F ⟶ G) :
      ((zeroCocycle (k := k) f).1 : ModuleCat.of k (Cochain F G 0)) = Cochain.ofHom f := by
    rw [hc]
    have : Cochain.ofHom f = (Cochain.ofHom (𝟙 F)).comp (Cochain.ofHom f) (zero_add 0) := by simp
    rw [this, ← Cochain.smul_comp, hid]
  refine ⟨⟨fun y x n => Equiv.refl (Cochain y x n), fun y y' x n f c => ?_⟩, fun {y x f g} H => ?_⟩
  · refine (eHomWhiskerRight_f (k := k) f x n c).trans ?_
    refine Eq.trans ?_ (dgComp_ofHom (k := k) f n c)
    exact congrArg (fun t => dgComp k (p := 0) (X := y) t c (zero_add n)) (hof y y' f)
  · obtain ⟨b, hb⟩ := Cochain.equivHomotopy g f H
    exact ⟨b, (sub_eq_iff_eq_add.mpr hb).symm.trans
      (congrArg₂ (fun s t : Cochain y x 0 => s - t) (hof y x g) (hof y x f)).symm⟩

variable [EnrichedOrdinaryCategory (Cochains k) (CochainComplex A ℤ)]

open MathlibExt.AlgebraicTopology.QuasicategoricalModels in
/- For an enrichment of the category of cochain complexes in `A` which satisfies
`IsCochainEnrichment`, the map from the nerve of the category of cochain complexes to the simplicial
nerve of the associated simplicial category sends every homotopy equivalence to an equivalence. -/
theorem isEquivalenceEdge_of_homotopyEquivalences (h : IsCochainEnrichment k A)
    {K L : CochainComplex A ℤ} (f : K ⟶ L) (hf : homotopyEquivalences A (.up ℤ) f) :
    IsEquivalenceEdge (SimplicialNerve (DGSimplicial (k := k) (CochainComplex A ℤ)))
      ((nerveMap (underlyingToDGSimplicial k (CochainComplex A ℤ)) ≫
        SimplicialNerve.fromNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  obtain ⟨e, rfl⟩ := hf
  have key {M N : CochainComplex A ℤ} (u : M ⟶ N) (v : N ⟶ M) (H : Homotopy (u ≫ v) (𝟙 M)) :
      HomHomotopic (𝟙 (dgSimplicialObj k M)) (dgSimplicialHom k u ≫ dgSimplicialHom k v) := by
    obtain ⟨b, hb⟩ := h.exists_boundary H
    rw [← dgSimplicialHom_comp]
    refine Eq.mp (congrArg (HomHomotopic · _) ?_) (homHomotopic_dgSimplicialHom b hb)
    exact (underlyingToDGSimplicial k (CochainComplex A ℤ)).map_id M
  change IsEquivalenceEdge _ ((SimplicialNerve.fromNerve _).app (op ⦋1⦌)
    ((nerveMap (underlyingToDGSimplicial k (CochainComplex A ℤ))).app (op ⦋1⦌)
      (ComposableArrows.mk₁ e.hom)))
  rw [nerveMap_app_mk₁]
  exact isEquivalenceEdge_morEdge _ _ (key _ _ e.homotopyHomInvId) (key _ _ e.homotopyInvHomId)

variable [HasBinaryBiproducts A]

section
variable (e : ∀ (y x : CochainComplex A ℤ) (n : ℤ), (y ⟶[Cochains k] x).X n ≃ Cochain y x n)
  (he : ∀ (y y' x : CochainComplex A ℤ) (n : ℤ) (f : y ⟶ y') (c : (y' ⟶[Cochains k] x).X n),
    e y x n ((eHomWhiskerRight (Cochains k) f x).f n c) =
      (Cochain.ofHom f).comp (e y' x n c) (zero_add n))
include he

private lemma degreewiseRepresentable_of_equiv :
    DegreewiseRepresentable k (CochainComplex A ℤ) := by
  intro x n _
  obtain ⟨r, ω, h⟩ := exists_universal_cochain x (-(n : ℤ))
  refine ⟨r, (e _ _ _).symm ω, fun y c => ?_⟩
  have key (f : y ⟶ r) : (eHomWhiskerRight (Cochains k) f x).f (-(n : ℤ)) ((e _ _ _).symm ω) = c ↔
      (Cochain.ofHom f).comp ω (zero_add _) = e _ _ _ c := by
    rw [← (e y x _).injective.eq_iff, he, Equiv.apply_symm_apply]
  simpa only [key] using h y (e _ _ _ c)

private lemma inducesFibrations_inr (P : CochainComplex A ℤ) :
    InducesFibrations (dgSimplicialHom k (mappingCone.inr (𝟙 P))) := by
  refine inducesFibrations_dgSimplicialHom _ fun x n c => ?_
  obtain ⟨c', hc'⟩ := exists_inr_comp P x n (e _ _ _ c)
  refine ⟨(e _ _ _).symm c', (e _ _ _).injective ?_⟩
  rw [he, Equiv.apply_symm_apply, hc']

end

variable [HasFiniteProducts (CochainComplex A ℤ)] [HasProducts.{u} (CochainComplex A ℤ)]
  [HasEqualizers (CochainComplex A ℤ)]

open MathlibExt.AlgebraicTopology.QuasicategoricalModels in
/- Let `A` be a preadditive category with binary biproducts, such that the category of cochain
complexes in `A` has products and equalizers, and consider an enrichment of this category which
satisfies `IsCochainEnrichment k A`. Let `p : U ⟶ V` be an inner fibration of quasicategories. A
lifting problem against `p` of the map from the nerve of the category of cochain complexes to the
simplicial nerve of the associated simplicial category, given by `f` and `g`, has a solution if `f`
sends every homotopy equivalence to an equivalence of `U`. -/
theorem exists_lift_dgNerve
    (h : IsCochainEnrichment k A) {U V : SSet.{max u w}} {p : U ⟶ V} [SSet.InnerFibration p]
    [SSet.Quasicategory V] (f : nerve (CochainComplex A ℤ) ⟶ U)
    (g : SimplicialNerve (DGSimplicial (k := k) (CochainComplex A ℤ)) ⟶ V)
    (hf : f ≫ p = (nerveMap (underlyingToDGSimplicial k (CochainComplex A ℤ)) ≫
      SimplicialNerve.fromNerve _) ≫ g)
    (hi : ∀ {K L : CochainComplex A ℤ} (i : K ⟶ L), homotopyEquivalences A (.up ℤ) i →
      IsEquivalenceEdge U (f.app (op ⦋1⦌) (ComposableArrows.mk₁ i))) :
    ∃ F : SimplicialNerve (DGSimplicial (k := k) (CochainComplex A ℤ)) ⟶ U,
      (nerveMap (underlyingToDGSimplicial k (CochainComplex A ℤ)) ≫
        SimplicialNerve.fromNerve _) ≫ F = f ∧ F ≫ p = g := by
  obtain ⟨e, he⟩ := h.exists_equiv
  let Φ := underlyingToDGSimplicial k (CochainComplex A ℤ)
  let I := dgSimplicialToUnderlying k (CochainComplex A ℤ)
  have h₁ : nerveMap Φ ≫ nerveMap I = 𝟙 _ := by
    change nerveMap (Φ ⋙ I) = _
    rw [underlyingToDGSimplicial_comp_dgSimplicialToUnderlying]; rfl
  have h₂ : nerveMap I ≫ nerveMap Φ = 𝟙 _ := by
    change nerveMap (I ⋙ Φ) = _
    rw [dgSimplicialToUnderlying_comp_underlyingToDGSimplicial]; rfl
  have : HasProducts.{u} (DGSimplicial (k := k) (CochainComplex A ℤ)) := fun J =>
    Adjunction.hasLimitsOfShape_of_equivalence Φ.inv
  have : HasEqualizers (DGSimplicial (k := k) (CochainComplex A ℤ)) :=
    Adjunction.hasLimitsOfShape_of_equivalence Φ.inv
  have hf' : (nerveMap I ≫ f) ≫ p = SimplicialNerve.fromNerve _ ≫ g := by
    rw [Category.assoc, hf, Category.assoc, ← Category.assoc, h₂, Category.id_comp]
  obtain ⟨F, hF, hF'⟩ := exists_lift_fromNerve
    (levelwiseRepresentable_dgSimplicial (degreewiseRepresentable_of_equiv e he)) (p := p)
    (nerveMap I ≫ f) g hf' fun {p₀ p₁} i r hir hr => by
      let i₀ := I.map i
      let r₀ := I.map r
      have hr₀ : dgSimplicialHom k r₀ = r := dgSimplicialHom_dgSimplicialToUnderlying r
      have hir₀ : i₀ ≫ r₀ = 𝟙 _ :=
        (I.map_comp i r).symm.trans ((congrArg I.map hir).trans (I.map_id _))
      obtain ⟨h, hh, -⟩ := hr _ (inducesFibrations_inr e he (I.obj p₁))
        (dgSimplicialHom k (𝟙 (I.obj p₁) - r₀ ≫ i₀))
        (dgSimplicialHom k (0 : mappingCone (𝟙 (I.obj p₁)) ⟶ I.obj p₀)) (by
          rw [← hr₀, ← dgSimplicialHom_comp, ← dgSimplicialHom_comp, comp_zero,
            Preadditive.sub_comp, Category.id_comp, Category.assoc, hir₀, Category.comp_id,
            sub_self])
      let h₀ := I.map h
      have hh₀ : mappingCone.inr (𝟙 (I.obj p₁)) ≫ h₀ = 𝟙 (I.obj p₁) - r₀ ≫ i₀ := by
        apply (dgSimplicialHom_bijective (k := k) _ _).1
        rw [dgSimplicialHom_comp, ← hh]
        exact congrArg _ (dgSimplicialHom_dgSimplicialToUnderlying h)
      have H : Homotopy (𝟙 (I.obj p₁) - r₀ ≫ i₀) 0 :=
        (Homotopy.ofEq hh₀.symm).trans (homotopyOfInr h₀)
      have H' : Homotopy (r₀ ≫ i₀) (𝟙 (I.obj p₁)) := (Homotopy.equivSubZero.symm H).symm
      change IsEquivalenceEdge U
        (f.app (op ⦋1⦌) ((nerveMap I).app (op ⦋1⦌) (ComposableArrows.mk₁ i)))
      rw [nerveMap_app_mk₁]
      exact hi i₀ ⟨⟨i₀, r₀, Homotopy.ofEq hir₀, H'⟩, rfl⟩
  refine ⟨F, ?_, hF'⟩
  rw [Category.assoc, hF, ← Category.assoc, h₁, Category.id_comp]

end cochains

end MathlibExt.DGSource
