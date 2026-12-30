/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPathFactorization
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Fibrations of DG categories: composites, factorizations and pullbacks

A fibration of DG categories is a DG functor which is surjective on Hom complexes and has the
isomorphism lifting property on degree-zero homotopy categories. Fibrations are stable under
composition, every DG functor between small DG categories is a quasi-equivalence followed by a
fibration, and every fibration has a pullback along every DG functor, which is again a fibration.

The strict pullback of two DG functors `P` from `A` to `C` and `G` from `B` to `C` has as objects
the pairs of an object `a` of `A` and an object `b` of `B` with `P a = G b`, and as morphisms the
pairs of morphisms with the same image in `C`.

## Main definitions

* `LiftsHomotopyEquivs`: strict lifting of homotopy equivalences along a DG functor.
* `StrictPullback`: the objects of the strict pullback, with the DG category
  `StrictPullback.instDGCategory`, its projections `StrictPullback.pr₁` and `StrictPullback.pr₂`,
  and the induced DG functors `StrictPullback.lift`.
* `fibrations`: the class of fibrations of small DG categories.

## Main results

* `isIsofibration_iff`: for a DG functor which is surjective on Hom complexes, the isomorphism
  lifting property amounts to strict lifting of homotopy equivalences.
* `StrictPullback.isHomotopyEquiv_of_components`: homotopy equivalences in a strict pullback.
* `exists_isPullback`: the pullback of a fibration along a DG functor.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts

namespace MathlibExt.CategoryTheory.DGFibrations

universe v w w₁ w₂

variable {R : Type v} [CommRing R] {A : Type w} {B : Type w₁} [DGCategory R A] [DGCategory R B]

section Lifting

variable {F : EnrichedFunctor (Cochains R) A B}

/- Let `F` be a DG functor which is surjective on Hom complexes, and let `t : x ⟶ y` be a homotopy
equivalence in its source. Let `τ' : F y ⟶ F x` be a closed morphism of degree zero and `η'` a
morphism of degree `-1` such that `F(t)` followed by `τ'` is `1 + d η'`. Then there are a closed
morphism `τ : y ⟶ x` with `F(τ) = τ'` and a morphism `η` with `F(η) = η'` such that `t` followed
by `τ` is `1 + d η`. -/
theorem exists_lift_homotopyInverse
    (hF : ∀ (x y : A) (n : ℤ), Function.Surjective (F.dgMap n : DGHom R n x y → _))
    {x y : A} {t : DGHom R 0 x y} (ht : IsHomotopyEquiv t) (τ' : DGHom R 0 (F.obj y) (F.obj x))
    (hτ' : ((dgHomComplex R _ _).d 0 1).hom τ' = 0) (η' : DGHom R (-1) (F.obj x) (F.obj x))
    (h : dgComp R (F.dgMap 0 t) τ' (add_zero 0) =
      dgId R (F.obj x) + ((dgHomComplex R _ _).d (-1) 0).hom η') :
    ∃ (τ : DGHom R 0 y x) (η : DGHom R (-1) x x), ((dgHomComplex R _ _).d 0 1).hom τ = 0 ∧
      dgComp R t τ (add_zero 0) = dgId R x + ((dgHomComplex R _ _).d (-1) 0).hom η ∧
      F.dgMap 0 τ = τ' ∧ F.dgMap (-1) η = η' := by
  obtain ⟨ht₀, τ₀, hτ₀, ⟨η₀, hη₀⟩, ⟨η₀', hη₀'⟩⟩ := isHomotopyEquiv_iff.1 ht
  have hFτ₀ : ((dgHomComplex R _ _).d 0 1).hom (F.dgMap 0 τ₀) = 0 := by
    rw [← F.dgMap_d, hτ₀, map_zero]
  -- The first correction makes the inverse strict over the target.
  have e₁ : τ' + dgComp R (((dgHomComplex R _ _).d (-1) 0).hom (F.dgMap (-1) η₀')) τ'
      (add_zero 0) = F.dgMap 0 τ₀ +
        dgComp R (F.dgMap 0 τ₀) (((dgHomComplex R _ _).d (-1) 0).hom η') (add_zero 0) := by
    have := dgComp_assoc R (F.dgMap 0 τ₀) (F.dgMap 0 t) τ' (add_zero 0) (add_zero 0) rfl
    rwa [← F.dgMap_dgComp, hη₀', h, map_add, F.dgMap_dgId, F.dgMap_d, add_dgComp, dgId_dgComp,
      dgComp_add, dgComp_dgId] at this
  obtain ⟨ω, hω⟩ := hF y x (-1) (dgComp R (F.dgMap 0 τ₀) η' (zero_add (-1)) -
    dgComp R (F.dgMap (-1) η₀') τ' (add_zero (-1)))
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ₁, τ₁ = τ₀ + ((dgHomComplex R y x).d (-1) 0).hom ω := ⟨_, rfl⟩
  obtain ⟨η₁, hη₁⟩ : ∃ η₁, η₁ = η₀ + dgComp R t ω (zero_add (-1)) := ⟨_, rfl⟩
  have hdτ₁ : ((dgHomComplex R y x).d 0 1).hom τ₁ = 0 := by
    rw [hτ₁, map_add, hτ₀, d_d_apply, add_zero]
  have hFτ₁ : F.dgMap 0 τ₁ = τ' := by
    rw [hτ₁, map_add, F.dgMap_d, hω, map_sub,
      dgHomComplex_d_dgComp R (zero_add 1) (by omega : -1 + 1 = (0 : ℤ)) (by omega) (F.dgMap 0 τ₀),
      dgHomComplex_d_dgComp R (by omega : -1 + 1 = (0 : ℤ)) (zero_add 1) (by omega)
        (F.dgMap (-1) η₀'), hFτ₀, hτ']
    simp only [zero_dgComp, dgComp_zero, smul_zero, zero_add, add_zero, Int.negOnePow_zero,
      one_smul]
    rw [add_sub, ← e₁, add_sub_cancel_right]
  have htτ₁ : dgComp R t τ₁ (add_zero 0) =
      dgId R x + ((dgHomComplex R _ _).d (-1) 0).hom η₁ := by
    rw [hτ₁, hη₁, dgComp_add, hη₀, map_add,
      dgHomComplex_d_dgComp R (zero_add 1) (by omega : -1 + 1 = (0 : ℤ)) (by omega) t ω, ht₀]
    simp only [zero_dgComp, zero_add, Int.negOnePow_zero, one_smul]
    abel
  -- The second correction makes the homotopy strict over the target.
  obtain ⟨c, hc⟩ : ∃ c, c = F.dgMap (-1) η₁ - η' := ⟨_, rfl⟩
  have hdc : ((dgHomComplex R _ _).d (-1) 0).hom c = 0 := by
    have := congrArg (F.dgMap 0) htτ₁
    rw [F.dgMap_dgComp, hFτ₁, h, map_add, F.dgMap_dgId, F.dgMap_d, add_right_inj] at this
    rw [hc, map_sub, this, sub_self]
  obtain ⟨w, hw⟩ := hF y x (-1) (-dgComp R τ' c (zero_add (-1)))
  obtain ⟨g, hg⟩ := hF x x (-2) (dgComp R η' c (by omega))
  refine ⟨τ₁ + ((dgHomComplex R y x).d (-1) 0).hom w,
    η₁ + dgComp R t w (zero_add (-1)) + ((dgHomComplex R x x).d (-2) (-1)).hom g, ?_, ?_, ?_, ?_⟩
  · rw [map_add, hdτ₁, d_d_apply, add_zero]
  · rw [dgComp_add, htτ₁, map_add, map_add, d_d_apply,
      dgHomComplex_d_dgComp R (zero_add 1) (by omega : -1 + 1 = (0 : ℤ)) (by omega) t w, ht₀]
    simp only [zero_dgComp, zero_add, Int.negOnePow_zero, one_smul, add_zero]
    abel
  · rw [map_add, hFτ₁, F.dgMap_d, hw, map_neg,
      dgHomComplex_d_dgComp R (zero_add 1) (by omega : -1 + 1 = (0 : ℤ)) (by omega) τ' c, hτ', hdc]
    simp
  · rw [map_add, map_add, F.dgMap_dgComp, hw, F.dgMap_d, hg, dgComp_neg,
      ← dgComp_assoc R (F.dgMap 0 t) τ' c (add_zero 0) (zero_add (-1)) (by omega), h, add_dgComp,
      dgId_dgComp, dgHomComplex_d_dgComp R (by omega : -1 + 1 = (0 : ℤ))
        (by omega : -1 + 1 = (0 : ℤ)) (by omega) η' c, hdc, dgComp_zero, smul_zero, hc]
    abel

variable (F) in
/- A DG functor `F` lifts homotopy equivalences when, for every object `x` of its source, every
homotopy equivalence from `F x` to an object `y` is the image under `F` of a homotopy equivalence
from `x` to an object `x'` with `F x' = y`. -/
def LiftsHomotopyEquivs : Prop :=
  ∀ (x : A) (y : B) (c : DGHom R 0 (F.obj x) y), IsHomotopyEquiv c →
    ∃ (x' : A) (_ : F.obj x' = y) (t : DGHom R 0 x x'), IsHomotopyEquiv t ∧ F.dgMap 0 t ≍ c

/- A DG functor which is surjective on Hom complexes has the isomorphism lifting property on
degree-zero homotopy categories if and only if it lifts homotopy equivalences. -/
theorem isIsofibration_iff
    (hF : ∀ (x y : A) (n : ℤ), Function.Surjective (F.dgMap n : DGHom R n x y → _)) :
    IsIsofibration F.mapDGHomotopyCategory ↔ LiftsHomotopyEquivs F := by
  constructor
  · intro h x y c hc
    have := hc.2
    let e : DGHomotopyCategory.of R (F.obj x) ≅ DGHomotopyCategory.of R y :=
      asIso (DGHomotopyCategory.homOf R c hc.1)
    obtain ⟨x', ε, h', hε⟩ := h (DGHomotopyCategory.of R x) (DGHomotopyCategory.of R y) e
    obtain ⟨x', rfl⟩ := DGHomotopyCategory.of_surjective R x'
    obtain rfl : F.obj x' = y := congrArg (DGHomotopyCategory.underlying R) h'
    obtain ⟨t, ht, htε⟩ := exists_isHomotopyEquiv ε
    have h₁ : DGHomotopyCategory.homOf R (F.dgMap 0 t) (ht.map F).1 =
        DGHomotopyCategory.homOf R c hc.1 := by
      refine (F.mapDGHomotopyCategory_map_homOf t ht.1).symm.trans ?_
      rw [htε]
      exact ((Category.comp_id _).symm.trans (congrArg Iso.hom hε) :)
    obtain ⟨w₀, hw₀⟩ := (mem_dgBoundaries R).1 ((DGHomotopyCategory.homOf_eq_iff R _ _).1 h₁)
    obtain ⟨w, rfl⟩ := hF x x' (-1) w₀
    refine ⟨x', rfl, _, ht.add_coboundary (-w), heq_of_eq ?_⟩
    have h₂ : ((dgHomComplex R _ _).d (-1) 0).hom (F.dgMap (-1) w) = F.dgMap 0 t - c := hw₀
    rw [map_add, F.dgMap_d, map_neg, map_neg, h₂]
    abel
  · intro h x y e
    obtain ⟨x, rfl⟩ := DGHomotopyCategory.of_surjective R x
    obtain ⟨y, rfl⟩ := DGHomotopyCategory.of_surjective R y
    obtain ⟨c, hc, hce⟩ := exists_isHomotopyEquiv (x := F.obj x) e
    obtain ⟨x', rfl, t, ht, htc⟩ := h x y c hc
    have := ht.2
    refine ⟨DGHomotopyCategory.of R x', asIso (DGHomotopyCategory.homOf R t ht.1), rfl, ?_⟩
    refine Iso.ext ((Category.comp_id _).trans (Eq.trans ?_ hce))
    exact (F.mapDGHomotopyCategory_map_homOf t ht.1).trans
      (homOf_congr (eq_of_heq htc) _ _)

end Lifting

section HEq

variable {x x' y y' z z' : B} (hx : x = x') (hy : y = y') (hz : z = z')

include hx hy

private lemma heq_zero (n : ℤ) : (0 : DGHom R n x y) ≍ (0 : DGHom R n x' y') := by
  subst hx hy
  rfl

private lemma heq_add {n : ℤ} {a b : DGHom R n x y} {a' b' : DGHom R n x' y'} (ha : a ≍ a')
    (hb : b ≍ b') : a + b ≍ a' + b' := by
  subst hx hy
  rw [eq_of_heq ha, eq_of_heq hb]

private lemma heq_smul {n : ℤ} (r : R) {a : DGHom R n x y} {a' : DGHom R n x' y'} (ha : a ≍ a') :
    r • a ≍ r • a' := by
  subst hx hy
  rw [eq_of_heq ha]

private lemma heq_d (n m : ℤ) {a : DGHom R n x y} {a' : DGHom R n x' y'} (ha : a ≍ a') :
    ((dgHomComplex R x y).d n m).hom a ≍ ((dgHomComplex R x' y').d n m).hom a' := by
  subst hx hy
  rw [eq_of_heq ha]

include hz in
private lemma heq_dgComp {p q n : ℤ} (h : p + q = n) {a : DGHom R p x y} {a' : DGHom R p x' y'}
    {b : DGHom R q y z} {b' : DGHom R q y' z'} (ha : a ≍ a') (hb : b ≍ b') :
    dgComp R a b h ≍ dgComp R a' b' h := by
  subst hx hy hz
  rw [eq_of_heq ha, eq_of_heq hb]

omit hy in
private lemma heq_dgId : dgId R x ≍ dgId R x' := by
  subst hx
  rfl

end HEq

variable {C : Type w₂} [DGCategory R C]

/- An object of the strict pullback of two DG functors `P` and `G` with the same target: an object
of the source of `P` and an object of the source of `G` with the same image. -/
@[ext]
structure StrictPullback (P : EnrichedFunctor (Cochains R) A C)
    (G : EnrichedFunctor (Cochains R) B C) where
  /- The object of the source of the first DG functor. -/
  fst : A
  /- The object of the source of the second DG functor. -/
  snd : B
  condition : P.obj fst = G.obj snd

namespace StrictPullback

variable {P : EnrichedFunctor (Cochains R) A C} {G : EnrichedFunctor (Cochains R) B C}

/- The morphisms of degree `n` from `(a, b)` to `(a', b')` in the strict pullback of `P` and `G`:
the submodule of pairs of morphisms `a ⟶ a'` and `b ⟶ b'` of degree `n` with the same image. The
images are compared by heterogeneous equality, since `P a` and `G b` are equal but need not be so
by definition. -/
def Hom (X Y : StrictPullback P G) (n : ℤ) :
    Submodule R (DGHom R n X.fst Y.fst × DGHom R n X.snd Y.snd) where
  carrier := {a | P.dgMap n a.1 ≍ G.dgMap n a.2}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add]
    exact heq_add X.condition Y.condition ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, map_zero]
    exact heq_zero X.condition Y.condition n
  smul_mem' r a ha := by
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, map_smul]
    exact heq_smul X.condition Y.condition r ha

lemma mem_hom_iff {X Y : StrictPullback P G} {n : ℤ}
    {a : DGHom R n X.fst Y.fst × DGHom R n X.snd Y.snd} :
    a ∈ Hom X Y n ↔ P.dgMap n a.1 ≍ G.dgMap n a.2 :=
  Iff.rfl

/- The Hom complex between two objects of the strict pullback, with the componentwise
differential. -/
def homComplex (X Y : StrictPullback P G) : CochainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (Hom X Y n)
  d i j := ModuleCat.ofHom (LinearMap.restrict
    (((dgHomComplex R X.fst Y.fst).d i j).hom.prodMap ((dgHomComplex R X.snd Y.snd).d i j).hom)
    (fun a ha ↦ by
      rw [mem_hom_iff, LinearMap.prodMap_apply, P.dgMap_d, G.dgMap_d]
      exact heq_d X.condition Y.condition i j ha))
  shape i j h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ Subtype.ext ?_)
    change (_, _) = (0, 0)
    rw [(dgHomComplex R X.fst Y.fst).shape i j h, (dgHomComplex R X.snd Y.snd).shape i j h]
    rfl
  d_comp_d' i j l _ _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ Subtype.ext ?_)
    exact Prod.ext (d_d_apply i j l _) (d_d_apply i j l _)

/- Composition in the strict pullback, which is componentwise. -/
def homComp (X Y Z : StrictPullback P G) (p q n : ℤ) (h : p + q = n) :
    Hom X Y p →ₗ[R] Hom Y Z q →ₗ[R] Hom X Z n :=
  LinearMap.mk₂ R (fun a b ↦ ⟨(dgComp R a.1.1 b.1.1 h, dgComp R a.1.2 b.1.2 h), by
      rw [mem_hom_iff, P.dgMap_dgComp, G.dgMap_dgComp]
      exact heq_dgComp X.condition Y.condition Z.condition h a.2 b.2⟩)
    (fun a a' b ↦ Subtype.ext (Prod.ext (add_dgComp ..) (add_dgComp ..)))
    (fun r a b ↦ Subtype.ext (Prod.ext (smul_dgComp ..) (smul_dgComp ..)))
    (fun a b b' ↦ Subtype.ext (Prod.ext (dgComp_add ..) (dgComp_add ..)))
    (fun r a b ↦ Subtype.ext (Prod.ext (dgComp_smul ..) (dgComp_smul ..)))

variable (P G) in
/- The explicit Hom-complex data of the strict pullback, with componentwise identities. -/
def data : DGCategoryData R (StrictPullback P G) where
  hom := homComplex
  comp {X Y Z} p q n h := homComp X Y Z p q n h
  id X := ⟨(dgId R X.fst, dgId R X.snd), by
    rw [mem_hom_iff, P.dgMap_dgId, G.dgMap_dgId]
    exact heq_dgId X.condition⟩
  d_comp h a b := Subtype.ext (Prod.ext (dgDifferential_dgComp R a.1.1 b.1.1 h)
    (dgDifferential_dgComp R a.1.2 b.1.2 h))
  comp_assoc hpq hqr h a b c := Subtype.ext (Prod.ext (dgComp_assoc R a.1.1 b.1.1 c.1.1 hpq hqr h)
    (dgComp_assoc R a.1.2 b.1.2 c.1.2 hpq hqr h))
  id_comp a := Subtype.ext (Prod.ext (dgId_dgComp R a.1.1) (dgId_dgComp R a.1.2))
  comp_id a := Subtype.ext (Prod.ext (dgComp_dgId R a.1.1) (dgComp_dgId R a.1.2))

/- The strict pullback of two DG functors with the same target is a DG category. -/
instance instDGCategory : DGCategory R (StrictPullback P G) := (data P G).toDGCategory

lemma dgComp_eq {X Y Z : StrictPullback P G} {p q n : ℤ} (a : Hom X Y p) (b : Hom Y Z q)
    (h : p + q = n) :
    dgComp R (X := X) (Y := Y) (Z := Z) a b h = homComp X Y Z p q n h a b :=
  (data P G).dgComp_toDGCategory a b h

lemma coe_dgId (X : StrictPullback P G) :
    (dgId R X : Hom X X 0).1 = (dgId R X.fst, dgId R X.snd) :=
  congrArg Subtype.val ((data P G).dgId_toDGCategory X)

variable (P G) in
/- The projection from the strict pullback of `P` and `G` to the source of `P`. -/
def pr₁ : EnrichedFunctor (Cochains R) (StrictPullback P G) A :=
  EnrichedFunctor.ofDGMap fst (fun {X Y} n ↦ LinearMap.fst R _ _ ∘ₗ (Hom X Y n).subtype)
    (fun _ _ ↦ rfl)
    (fun X ↦ congrArg Prod.fst (coe_dgId X))
    (fun {X Y Z _ _ n} a b h ↦ congrArg (fun c : Hom X Z n ↦ c.1.1)
      (dgComp_eq (X := X) (Y := Y) (Z := Z) a b h))

variable (P G) in
/- The projection from the strict pullback of `P` and `G` to the source of `G`. -/
def pr₂ : EnrichedFunctor (Cochains R) (StrictPullback P G) B :=
  EnrichedFunctor.ofDGMap snd (fun {X Y} n ↦ LinearMap.snd R _ _ ∘ₗ (Hom X Y n).subtype)
    (fun _ _ ↦ rfl)
    (fun X ↦ congrArg Prod.snd (coe_dgId X))
    (fun {X Y Z _ _ n} a b h ↦ congrArg (fun c : Hom X Z n ↦ c.1.2)
      (dgComp_eq (X := X) (Y := Y) (Z := Z) a b h))

@[simp]
lemma pr₁_dgMap {X Y : StrictPullback P G} {n : ℤ} (a : Hom X Y n) :
    (pr₁ P G).dgMap (X := X) (Y := Y) n a = a.1.1 :=
  EnrichedFunctor.dgMap_apply (pr₁ P G) (X := X) (Y := Y) a

@[simp]
lemma pr₂_dgMap {X Y : StrictPullback P G} {n : ℤ} (a : Hom X Y n) :
    (pr₂ P G).dgMap (X := X) (Y := Y) n a = a.1.2 :=
  EnrichedFunctor.dgMap_apply (pr₂ P G) (X := X) (Y := Y) a

variable (P G) in
lemma pr₁_comp : (pr₁ P G).comp (Cochains R) P = (pr₂ P G).comp (Cochains R) G :=
  dgFunctor_ext (fun X ↦ X.condition) (fun X Y n (a : Hom X Y n) ↦
    ((heq_of_eq ((EnrichedFunctor.comp_dgMap (pr₁ P G) P (X := X) (Y := Y) a).trans
      (congrArg (P.dgMap n) (pr₁_dgMap a)))).trans a.2).trans
      (heq_of_eq ((EnrichedFunctor.comp_dgMap (pr₂ P G) G (X := X) (Y := Y) a).trans
        (congrArg (G.dgMap n) (pr₂_dgMap a))).symm))

variable {D : Type*} [DGCategory R D]

/- The DG functor into the strict pullback of `P` and `G` with components `S` and `T`, for DG
functors `S` and `T` such that `S` followed by `P` equals `T` followed by `G`. -/
def lift (S : EnrichedFunctor (Cochains R) D A) (T : EnrichedFunctor (Cochains R) D B)
    (h : S.comp (Cochains R) P = T.comp (Cochains R) G) :
    EnrichedFunctor (Cochains R) D (StrictPullback P G) :=
  EnrichedFunctor.ofDGMap
    (fun z ↦ ⟨S.obj z, T.obj z, congrArg (fun K : EnrichedFunctor (Cochains R) D C ↦ K.obj z) h⟩)
    (fun {x y} n ↦ LinearMap.codRestrict _ ((S.dgMap n).prod (T.dgMap n)) (fun a ↦ by
      have := dgMap_heq_of_eq h a
      rwa [EnrichedFunctor.comp_dgMap, EnrichedFunctor.comp_dgMap] at this))
    (fun {x y} n a ↦ Subtype.ext (Prod.ext (S.dgMap_dgDifferential a) (T.dgMap_dgDifferential a)))
    (fun x ↦ Subtype.ext ((Prod.ext (S.dgMap_dgId x) (T.dgMap_dgId x)).trans (coe_dgId _).symm))
    (fun {x y z p q n} a b h ↦ by
      refine Eq.trans ?_ (dgComp_eq _ _ h).symm
      exact Subtype.ext (Prod.ext (S.dgMap_dgComp a b h) (T.dgMap_dgComp a b h)))

lemma lift_comp_pr₁ (S : EnrichedFunctor (Cochains R) D A) (T : EnrichedFunctor (Cochains R) D B)
    (h : S.comp (Cochains R) P = T.comp (Cochains R) G) :
    (lift S T h).comp (Cochains R) (pr₁ P G) = S :=
  dgFunctor_ext (fun _ ↦ rfl) (fun _ _ n a ↦ heq_of_eq (by
    rw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.dgMap_apply (lift S T h)]
    exact pr₁_dgMap _))

lemma lift_comp_pr₂ (S : EnrichedFunctor (Cochains R) D A) (T : EnrichedFunctor (Cochains R) D B)
    (h : S.comp (Cochains R) P = T.comp (Cochains R) G) :
    (lift S T h).comp (Cochains R) (pr₂ P G) = T :=
  dgFunctor_ext (fun _ ↦ rfl) (fun _ _ n a ↦ heq_of_eq (by
    rw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.dgMap_apply (lift S T h)]
    exact pr₂_dgMap _))

private lemma hom_heq {X X' Y Y' : StrictPullback P G} (hX : X = X') (hY : Y = Y') {n : ℤ}
    {a : Hom X Y n} {a' : Hom X' Y' n} (h₁ : a.1.1 ≍ a'.1.1) (h₂ : a.1.2 ≍ a'.1.2) : a ≍ a' := by
  subst hX hY
  exact heq_of_eq (Subtype.ext (Prod.ext (eq_of_heq h₁) (eq_of_heq h₂)))

lemma functor_ext {K K' : EnrichedFunctor (Cochains R) D (StrictPullback P G)}
    (h₁ : K.comp (Cochains R) (pr₁ P G) = K'.comp (Cochains R) (pr₁ P G))
    (h₂ : K.comp (Cochains R) (pr₂ P G) = K'.comp (Cochains R) (pr₂ P G)) : K = K' := by
  refine dgFunctor_ext (fun z ↦ StrictPullback.ext
    (congrArg (fun L : EnrichedFunctor (Cochains R) D A ↦ L.obj z) h₁)
    (congrArg (fun L : EnrichedFunctor (Cochains R) D B ↦ L.obj z) h₂)) (fun x y n a ↦ ?_)
  refine hom_heq (StrictPullback.ext
    (congrArg (fun L : EnrichedFunctor (Cochains R) D A ↦ L.obj x) h₁)
    (congrArg (fun L : EnrichedFunctor (Cochains R) D B ↦ L.obj x) h₂)) (StrictPullback.ext
    (congrArg (fun L : EnrichedFunctor (Cochains R) D A ↦ L.obj y) h₁)
    (congrArg (fun L : EnrichedFunctor (Cochains R) D B ↦ L.obj y) h₂)) ?_ ?_
  · have := dgMap_heq_of_eq h₁ a
    rw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.comp_dgMap] at this
    exact ((heq_of_eq (pr₁_dgMap _)).symm.trans this).trans (heq_of_eq (pr₁_dgMap _))
  · have := dgMap_heq_of_eq h₂ a
    rw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.comp_dgMap] at this
    exact ((heq_of_eq (pr₂_dgMap _)).symm.trans this).trans (heq_of_eq (pr₂_dgMap _))

end StrictPullback

section

variable {x x' y y' : B}

private lemma exists_heq (hx : x = x') (hy : y = y') {n : ℤ} (a' : DGHom R n x' y') :
    ∃ a : DGHom R n x y, a ≍ a' := by
  subst hx hy
  exact ⟨a', HEq.rfl⟩

private lemma isHomotopyEquiv_of_heq (hx : x = x') (hy : y = y') {u : DGHom R 0 x y}
    {u' : DGHom R 0 x' y'} (h : u ≍ u') (hu : IsHomotopyEquiv u') : IsHomotopyEquiv u := by
  subst hx hy
  rwa [eq_of_heq h]

end

namespace StrictPullback

variable {P : EnrichedFunctor (Cochains R) A C} {G : EnrichedFunctor (Cochains R) B C}

private lemma exists_rightInverse
    (hP : ∀ (x y : A) (n : ℤ), Function.Surjective (P.dgMap n : DGHom R n x y → _))
    {X Y : StrictPullback P G} (a : Hom X Y 0) (h₁ : IsHomotopyEquiv a.1.1)
    (h₂ : IsHomotopyEquiv a.1.2) :
    ∃ b : Hom Y X 0, IsHomotopyEquiv b.1.1 ∧ IsHomotopyEquiv b.1.2 ∧
      ∃ g : DGHom R (-1) X X, dgComp R (X := X) (Y := Y) (Z := X) a b (add_zero 0) =
        dgId R X + ((dgHomComplex R X X).d (-1) 0).hom g := by
  obtain ⟨-, σ, hσ, ⟨γ, hγ⟩, -⟩ := isHomotopyEquiv_iff.1 h₂
  obtain ⟨τ', hτ'⟩ := exists_heq Y.condition X.condition (G.dgMap 0 σ)
  obtain ⟨η', hη'⟩ := exists_heq X.condition X.condition (G.dgMap (-1) γ)
  obtain ⟨τ, η, hτ, htτ, hPτ, hPη⟩ := exists_lift_homotopyInverse hP h₁ τ' (by
    refine eq_of_heq ((heq_d Y.condition X.condition 0 1 hτ').trans ?_)
    rw [← G.dgMap_d, hσ, map_zero]
    exact (heq_zero Y.condition X.condition 1).symm) η' (by
    refine eq_of_heq ((heq_dgComp X.condition Y.condition X.condition _ a.2 hτ').trans ?_)
    rw [← G.dgMap_dgComp, hγ, map_add, G.dgMap_dgId, G.dgMap_d]
    exact (heq_add X.condition X.condition (heq_dgId X.condition)
      (heq_d X.condition X.condition (-1) 0 hη')).symm)
  refine ⟨⟨(τ, σ), (heq_of_eq hPτ).trans hτ'⟩, h₁.of_comp_eq hτ htτ, h₂.of_comp_eq hσ hγ,
    (⟨(η, γ), (heq_of_eq hPη).trans hη'⟩ : Hom X X (-1)), ?_⟩
  refine (dgComp_eq _ _ _).trans (Subtype.ext ?_)
  exact (Prod.ext htτ hγ : (_, _) = (dgId R X.fst, dgId R X.snd) + (_, _)).trans
    (congrArg₂ (· + ·) (coe_dgId X) rfl).symm

/- Let `P` and `G` be DG functors with the same target, with `P` surjective on Hom complexes. A
degree-zero morphism of their strict pullback is a homotopy equivalence as soon as both its
components are. -/
theorem isHomotopyEquiv_of_components
    (hP : ∀ (x y : A) (n : ℤ), Function.Surjective (P.dgMap n : DGHom R n x y → _))
    {X Y : StrictPullback P G} (a : Hom X Y 0) (h₁ : IsHomotopyEquiv a.1.1)
    (h₂ : IsHomotopyEquiv a.1.2) : IsHomotopyEquiv (R := R) (x := X) (y := Y) a := by
  have closed {X Y : StrictPullback P G} (a : Hom X Y 0) (h₁ : IsHomotopyEquiv a.1.1)
      (h₂ : IsHomotopyEquiv a.1.2) : a ∈ dgCycles R X Y :=
    (mem_dgCycles R).2 (Subtype.ext (Prod.ext (h₁.d_eq_zero 1) (h₂.d_eq_zero 1)))
  obtain ⟨b, hb₁, hb₂, hb⟩ := exists_rightInverse hP a h₁ h₂
  obtain ⟨c, hc₁, hc₂, hc⟩ := exists_rightInverse hP b hb₁ hb₂
  have e₁ := (homOf_comp_eq_id_iff (closed a h₁ h₂) (closed b hb₁ hb₂)).2 hb
  have e₂ := (homOf_comp_eq_id_iff (closed b hb₁ hb₂) (closed c hc₁ hc₂)).2 hc
  refine ⟨closed a h₁ h₂, ⟨DGHomotopyCategory.homOf R _ (closed b hb₁ hb₂), e₁, ?_⟩⟩
  have : DGHomotopyCategory.homOf R _ (closed a h₁ h₂) =
      DGHomotopyCategory.homOf R _ (closed c hc₁ hc₂) := by
    rw [← Category.comp_id (DGHomotopyCategory.homOf R _ (closed a h₁ h₂)), ← e₂, ← Category.assoc,
      e₁, Category.id_comp]
  rw [this, e₂]

lemma surjective_pr₂
    (hP : ∀ (x y : A) (n : ℤ), Function.Surjective (P.dgMap n : DGHom R n x y → _))
    (X Y : StrictPullback P G) (n : ℤ) :
    Function.Surjective ((pr₂ P G).dgMap n : DGHom R n X Y → _) := by
  intro b
  obtain ⟨c, hc⟩ := exists_heq X.condition Y.condition (G.dgMap n b)
  obtain ⟨a, ha⟩ := hP X.fst Y.fst n c
  exact ⟨(⟨(a, b), (heq_of_eq ha).trans hc⟩ : Hom X Y n), pr₂_dgMap _⟩

lemma liftsHomotopyEquivs_pr₂
    (hP : ∀ (x y : A) (n : ℤ), Function.Surjective (P.dgMap n : DGHom R n x y → _))
    (hP' : LiftsHomotopyEquivs P) : LiftsHomotopyEquivs (pr₂ P G) := by
  intro X y s hs
  obtain ⟨c, hc⟩ := exists_heq X.condition rfl (G.dgMap 0 s)
  obtain ⟨x', hx', t, ht, htc⟩ := hP' X.fst (G.obj y) c
    (isHomotopyEquiv_of_heq X.condition rfl hc (hs.map G))
  let a : Hom X (⟨x', y, hx'⟩ : StrictPullback P G) 0 := ⟨(t, s), htc.trans hc⟩
  exact ⟨⟨x', y, hx'⟩, rfl, a, isHomotopyEquiv_of_components hP a ht hs, heq_of_eq (pr₂_dgMap a)⟩

end StrictPullback

section DGCat

variable {k : Type v} [CommRing k]

/- A DG functor between small DG categories is a fibration if and only if it is surjective on Hom
complexes and lifts homotopy equivalences. -/
theorem isFibration_iff {C D : DGCat k} (f : C ⟶ D) :
    IsFibration f ↔ (∀ (x y : C) (n : ℤ),
      Function.Surjective (EnrichedFunctor.dgMap f n : DGHom k n x y → _)) ∧
        LiftsHomotopyEquivs f := by
  have h : (∀ (x y : C) (n : ℤ), Function.Surjective ((f.map x y).f n)) ↔
      ∀ (x y : C) (n : ℤ), Function.Surjective (EnrichedFunctor.dgMap f n : DGHom k n x y → _) :=
    forall_congr' fun x ↦ forall_congr' fun y ↦ forall_congr' fun n ↦ by
      have : (EnrichedFunctor.dgMap f n : DGHom k n x y → _) = (f.map x y).f n :=
        funext fun a ↦ EnrichedFunctor.dgMap_apply f a
      rw [this]
  rw [IsFibration, h]
  exact and_congr_right fun hf ↦ isIsofibration_iff hf

variable (k) in
/- The class of fibrations in the category of small DG categories over a commutative ring. -/
def fibrations : MorphismProperty (DGCat k) :=
  fun _ _ f ↦ IsFibration f

instance fibrations_isStableUnderComposition : (fibrations k).IsStableUnderComposition where
  comp_mem {X Y Z} f g hf hg := by
    replace hf := (isFibration_iff f).1 hf
    replace hg := (isFibration_iff g).1 hg
    refine (isFibration_iff _).2 ⟨fun x y n c ↦ ?_, fun x z c hc ↦ ?_⟩
    · obtain ⟨b, rfl⟩ := hg.1 _ _ n c
      obtain ⟨a, rfl⟩ := hf.1 _ _ n b
      exact ⟨a, EnrichedFunctor.comp_dgMap f g a⟩
    · obtain ⟨y, rfl, b, hb, hbc⟩ := hg.2 _ _ c hc
      obtain ⟨x', rfl, a, ha, hab⟩ := hf.2 _ _ b hb
      refine ⟨x', rfl, a, ha, HEq.trans (heq_of_eq ?_) hbc⟩
      exact (EnrichedFunctor.comp_dgMap f g a).trans
        (congrArg (EnrichedFunctor.dgMap g 0) (eq_of_heq hab))

instance quasiEquivalences_hasFactorization_fibrations :
    (quasiEquivalences k).HasFactorization (fibrations k) where
  nonempty_mapFactorizationData f := by
    obtain ⟨E, i, p, hi, hp, fac⟩ := exists_factorization f
    exact ⟨⟨E, i, p, fac, hi, hp⟩⟩

/- A fibration `p : E ⟶ E'` of small DG categories has a pullback along every DG functor
`g : B ⟶ E'`, and its projection to `B` is a fibration. -/
theorem exists_isPullback {E E' B : DGCat k} (p : E ⟶ E') (g : B ⟶ E') (hp : IsFibration p) :
    ∃ (Q : DGCat k) (fst : Q ⟶ E) (snd : Q ⟶ B), IsPullback fst snd p g ∧ IsFibration snd := by
  replace hp := (isFibration_iff p).1 hp
  refine ⟨DGCat.of k (StrictPullback p g), StrictPullback.pr₁ p g, StrictPullback.pr₂ p g,
    ⟨⟨StrictPullback.pr₁_comp p g⟩, ⟨Limits.PullbackCone.IsLimit.mk _
      (fun s ↦ StrictPullback.lift (P := p) (G := g) s.fst s.snd s.condition)
      (fun s ↦ StrictPullback.lift_comp_pr₁ (P := p) (G := g) s.fst s.snd s.condition)
      (fun s ↦ StrictPullback.lift_comp_pr₂ (P := p) (G := g) s.fst s.snd s.condition)
      (fun s m h₁ h₂ ↦ StrictPullback.functor_ext
        (h₁.trans (StrictPullback.lift_comp_pr₁ (P := p) (G := g) _ _ s.condition).symm)
        (h₂.trans (StrictPullback.lift_comp_pr₂ (P := p) (G := g) _ _ s.condition).symm))⟩⟩, ?_⟩
  exact (isFibration_iff _).2 ⟨StrictPullback.surjective_pr₂ hp.1,
    StrictPullback.liftsHomotopyEquivs_pr₂ hp.1 hp.2⟩

end DGCat

end MathlibExt.CategoryTheory.DGFibrations
