/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGQuasiEquivalenceTwoOfThree
public import MathlibExt.CategoryTheory.DGSource.DGFunctorHomComplex

/-!
# The mapping path category of a DG functor

The mapping path category of a DG functor `F` from `A` to `B` has as objects the triples of an
object `a` of `A`, an object `b` of `B` and a homotopy equivalence `u : F a ⟶ b`. Its projection
to `A` is a quasi-equivalence. Its projection to `B` is surjective on Hom complexes and has the
isomorphism lifting property on degree-zero homotopy categories.

Every DG functor between small DG categories is a quasi-equivalence followed by a fibration.

Composites of homogeneous morphisms are written in the order of `dgComp`: `f g` is `f` followed
by `g`.

## Main definitions

* `MappingPath`: the objects of the mapping path category.
* `MappingPath.instDGCategory`: the mapping path category.
* `MappingPath.fst`, `MappingPath.snd` and `MappingPath.incl`: the projections to `A` and `B`, and
  the DG functor from `A` given by the identities.

## Main results

* `MappingPath.isQuasiEquivalence_fst` and `MappingPath.isQuasiEquivalence_incl`: the projection
  to `A` and the DG functor from `A` are quasi-equivalences.
* `MappingPath.isIsofibration_snd`: isomorphism lifting for the projection to `B`.
* `exists_factorization`: the factorization of a DG functor.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts

namespace MathlibExt.CategoryTheory.DGFibrations

universe v w w₁

variable {R : Type v} [CommRing R] {A : Type w} {B : Type w₁} [DGCategory R A] [DGCategory R B]

/- Two DG functors are equal when they agree on objects and on homogeneous morphisms. -/
lemma dgFunctor_ext {F G : EnrichedFunctor (Cochains R) A B} (h₀ : ∀ x, F.obj x = G.obj x)
    (h : ∀ (x y : A) (n : ℤ) (a : DGHom R n x y), F.dgMap n a ≍ G.dgMap n a) : F = G := by
  obtain ⟨F₀, F₁, _, _⟩ := F
  obtain ⟨G₀, G₁, _, _⟩ := G
  obtain rfl : F₀ = G₀ := funext h₀
  congr
  ext x y n a
  exact (EnrichedFunctor.dgMap_apply _ a).symm.trans
    ((eq_of_heq (h x y n a)).trans (EnrichedFunctor.dgMap_apply _ a))

lemma dgMap_heq_of_eq {F F' : EnrichedFunctor (Cochains R) A B} (h : F = F') {x y : A} {n : ℤ}
    (a : DGHom R n x y) : F.dgMap n a ≍ F'.dgMap n a := by
  subst h
  rfl

/- An object of the mapping path category of a DG functor `F` from `A` to `B`: an object of `A`,
an object of `B`, and a homotopy equivalence from the image of the first to the second. -/
structure MappingPath (F : EnrichedFunctor (Cochains R) A B) where
  /- The object of the source category. -/
  src : A
  /- The object of the target category. -/
  tgt : B
  /- The homotopy equivalence between them. -/
  arrow : DGHom R 0 (F.obj src) tgt
  isHomotopyEquiv : IsHomotopyEquiv arrow

namespace MappingPath

variable {F : EnrichedFunctor (Cochains R) A B}

/- The morphisms of degree `n` from `(a, b, u)` to `(a', b', u')` in the mapping path category:
the triples of morphisms `a ⟶ a'` and `b ⟶ b'` of degree `n` and `F a ⟶ b'` of degree `n - 1`. -/
abbrev Hom (X Y : MappingPath F) (n : ℤ) : Type v :=
  DGHom R n X.src Y.src × DGHom R n X.tgt Y.tgt × DGHom R (n - 1) (F.obj X.src) Y.tgt

/- The differential of the mapping path category: a morphism `(α, β, h)` from `(a, b, u)` to
`(a', b', u')` has differential `(d α, d β, F(α) u' - u β - d h)`. -/
def homD (X Y : MappingPath F) {i j : ℤ} (h : i + 1 = j) : Hom X Y i →ₗ[R] Hom X Y j where
  toFun a := (((dgHomComplex R _ _).d i j).hom a.1, ((dgHomComplex R _ _).d i j).hom a.2.1,
    dgComp R (F.dgMap i a.1) Y.arrow (by omega) - dgComp R X.arrow a.2.1 (by omega) -
      ((dgHomComplex R _ _).d (i - 1) (j - 1)).hom a.2.2)
  map_add' a b := by
    ext <;> simp
    abel
  map_smul' r a := by
    ext <;> simp [smul_sub]

private lemma d_dgComp_arrow (Y : MappingPath F) {x : A} {i j : ℤ} (h : i + 1 = j)
    (a : DGHom R i x Y.src) {m n : ℤ} (hm : i + 0 = m) (hn : j + 0 = n) :
    ((dgHomComplex R (F.obj x) Y.tgt).d m n).hom (dgComp R (F.dgMap i a) Y.arrow hm) =
      dgComp R (F.dgMap j (((dgHomComplex R x Y.src).d i j).hom a)) Y.arrow hn := by
  rw [dgHomComplex_d_dgComp R h (zero_add 1) (by omega), Y.isHomotopyEquiv.d_eq_zero, F.dgMap_d]
  simp

private lemma d_arrow_dgComp (X : MappingPath F) {y : B} {i j : ℤ} (h : i + 1 = j)
    (b : DGHom R i X.tgt y) {m n : ℤ} (hm : 0 + i = m) (hn : 0 + j = n) :
    ((dgHomComplex R (F.obj X.src) y).d m n).hom (dgComp R X.arrow b hm) =
      dgComp R X.arrow (((dgHomComplex R X.tgt y).d i j).hom b) hn := by
  rw [dgHomComplex_d_dgComp R (zero_add 1) h (by omega), X.isHomotopyEquiv.d_eq_zero]
  simp

/- The Hom complex between two objects of the mapping path category. -/
def homComplex (X Y : MappingPath F) : CochainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (Hom X Y n)
  d i j := if h : i + 1 = j then ModuleCat.ofHom (homD X Y h) else 0
  shape i j h := dite_eq_right h
  d_comp_d' i j l hij hjl := by
    replace hij : i + 1 = j := hij
    replace hjl : j + 1 = l := hjl
    rw [dite_eq_left hij, dite_eq_left hjl]
    refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
    refine Prod.ext (d_d_apply _ _ _ _) (Prod.ext (d_d_apply _ _ _ _) ?_)
    change dgComp R (F.dgMap j (((dgHomComplex R _ _).d i j).hom a.1)) Y.arrow _ -
      dgComp R X.arrow (((dgHomComplex R _ _).d i j).hom a.2.1) _ -
      ((dgHomComplex R _ _).d (j - 1) (l - 1)).hom (_ - _ - _) = 0
    rw [map_sub, map_sub, d_d_apply, d_dgComp_arrow Y hij _ _ (by omega),
      d_arrow_dgComp X hij _ _ (by omega)]
    simp

lemma homComplex_d (X Y : MappingPath F) {i j : ℤ} (h : i + 1 = j) (a : Hom X Y i) :
    ((homComplex X Y).d i j).hom a = homD X Y h a := by
  have : (homComplex X Y).d i j = ModuleCat.ofHom (homD X Y h) := dite_eq_left h
  rw [this]
  rfl

/- Composition in the mapping path category: for `(α, β, h)` of degree `p` followed by
`(α', β', h')`, the composite is `(α α', β β', (-1) ^ p F(α) h' + h β')`. -/
def homComp (X Y Z : MappingPath F) (p q n : ℤ) (h : p + q = n) :
    Hom X Y p →ₗ[R] Hom Y Z q →ₗ[R] Hom X Z n :=
  LinearMap.mk₂ R (fun a b ↦ (dgComp R a.1 b.1 h, dgComp R a.2.1 b.2.1 h,
      p.negOnePow • dgComp R (F.dgMap p a.1) b.2.2 (by omega) +
        dgComp R a.2.2 b.2.1 (by omega)))
    (fun a a' b ↦ by
      ext <;> simp
      abel)
    (fun r a b ↦ by ext <;> simp [smul_comm r])
    (fun a b b' ↦ by
      ext <;> simp
      abel)
    (fun r a b ↦ by ext <;> simp [smul_comm r])

private lemma homD_homComp (X Y Z : MappingPath F) {p q n : ℤ} (h : p + q = n) (a : Hom X Y p)
    (b : Hom Y Z q) :
    homD X Z (rfl : n + 1 = n + 1) (homComp X Y Z p q n h a b) =
      homComp X Y Z (p + 1) q (n + 1) (by omega) (homD X Y rfl a) b +
        p.negOnePow • homComp X Y Z p (q + 1) (n + 1) (by omega) a (homD Y Z rfl b) := by
  obtain ⟨a₁, a₂, a₃⟩ := a
  obtain ⟨b₁, b₂, b₃⟩ := b
  refine Prod.ext (dgDifferential_dgComp R a₁ b₁ h) (Prod.ext (dgDifferential_dgComp R a₂ b₂ h) ?_)
  change dgComp R (F.dgMap n (dgComp R a₁ b₁ h)) Z.arrow _ -
      dgComp R X.arrow (dgComp R a₂ b₂ h) _ -
      ((dgHomComplex R _ _).d (n - 1) (n + 1 - 1)).hom
        (p.negOnePow • dgComp R (F.dgMap p a₁) b₃ _ + dgComp R a₃ b₂ _) =
    ((p + 1).negOnePow •
        dgComp R (F.dgMap (p + 1) (((dgHomComplex R _ _).d p (p + 1)).hom a₁)) b₃ _ +
      dgComp R (dgComp R (F.dgMap p a₁) Y.arrow _ - dgComp R X.arrow a₂ _ -
        ((dgHomComplex R _ _).d (p - 1) (p + 1 - 1)).hom a₃) b₂ _) +
    p.negOnePow • (p.negOnePow • dgComp R (F.dgMap p a₁) (dgComp R (F.dgMap q b₁) Z.arrow _ -
        dgComp R Y.arrow b₂ _ - ((dgHomComplex R _ _).d (q - 1) (q + 1 - 1)).hom b₃) _ +
      dgComp R a₃ (((dgHomComplex R _ _).d q (q + 1)).hom b₂) _)
  rw [F.dgMap_dgComp, dgComp_assoc R (F.dgMap p a₁) (F.dgMap q b₁) Z.arrow h
      (by omega : q + 0 = q + 1 - 1) (by omega),
    ← dgComp_assoc R X.arrow a₂ b₂ (by omega : 0 + p = p + 1 - 1) h (by omega),
    map_add, map_zsmul_unit,
    dgHomComplex_d_dgComp R rfl (by omega : q - 1 + 1 = q + 1 - 1) (by omega) (F.dgMap p a₁) b₃,
    dgHomComplex_d_dgComp R (by omega : p - 1 + 1 = p + 1 - 1) rfl (by omega) a₃ b₂, F.dgMap_d]
  simp only [sub_eq_add_neg, add_dgComp, neg_dgComp, dgComp_add, dgComp_neg]
  rw [dgComp_assoc R (F.dgMap p a₁) Y.arrow b₂ (by omega : p + 0 = p + 1 - 1)
    (by omega : 0 + q = q + 1 - 1) (by omega)]
  simp only [smul_add, smul_neg, smul_smul, Int.negOnePow_add, Int.negOnePow_one,
    Int.negOnePow_neg, Int.units_mul_self, one_smul, mul_neg, mul_one, Units.neg_smul]
  abel

/- The explicit Hom-complex data of the mapping path category. The identity of `(a, b, u)` is the
triple of the identities of `a` and `b` and zero. -/
def data (F : EnrichedFunctor (Cochains R) A B) : DGCategoryData R (MappingPath F) where
  hom := homComplex
  comp {X Y Z} p q n h := homComp X Y Z p q n h
  id X := (dgId R X.src, dgId R X.tgt, 0)
  d_comp {X Y Z p q n} h a b := by
    refine (homComplex_d X Z rfl _).trans ((homD_homComp X Y Z h a b).trans ?_)
    rw [← homComplex_d X Y rfl a, ← homComplex_d Y Z rfl b]
    rfl
  comp_assoc {W X Y Z p q r pq qr n} hpq hqr h a b c := by
    subst hpq
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact dgComp_assoc R a.1 b.1 c.1 rfl hqr h
    · exact dgComp_assoc R a.2.1 b.2.1 c.2.1 rfl hqr h
    · change (p + q).negOnePow • dgComp R (F.dgMap (p + q) (dgComp R a.1 b.1 rfl)) c.2.2 _ +
          dgComp R (p.negOnePow • dgComp R (F.dgMap p a.1) b.2.2 _ + dgComp R a.2.2 b.2.1 _)
            c.2.1 _ =
        p.negOnePow • dgComp R (F.dgMap p a.1) (q.negOnePow • dgComp R (F.dgMap q b.1) c.2.2 _ +
          dgComp R b.2.2 c.2.1 _) _ + dgComp R a.2.2 (dgComp R b.2.1 c.2.1 hqr) _
      rw [F.dgMap_dgComp, dgComp_assoc R (F.dgMap p a.1) (F.dgMap q b.1) c.2.2 rfl
          (by omega : q + (r - 1) = qr - 1) (by omega),
        add_dgComp, units_smul_dgComp, dgComp_assoc R (F.dgMap p a.1) b.2.2 c.2.1
          (by omega : p + (q - 1) = p + q - 1) (by omega : q - 1 + r = qr - 1) (by omega),
        dgComp_assoc R a.2.2 b.2.1 c.2.1 (by omega : p - 1 + q = p + q - 1) hqr (by omega),
        dgComp_add, dgComp_units_smul, smul_add, smul_smul, ← Int.negOnePow_add]
      abel
  id_comp {X Y q} a := by
    refine Prod.ext (dgId_dgComp R a.1) (Prod.ext (dgId_dgComp R a.2.1) ?_)
    change (0 : ℤ).negOnePow • dgComp R (F.dgMap 0 (dgId R X.src)) a.2.2 _ +
      dgComp R (0 : DGHom R (0 - 1) _ _) a.2.1 _ = a.2.2
    rw [F.dgMap_dgId, dgId_dgComp, zero_dgComp, Int.negOnePow_zero, one_smul, add_zero]
  comp_id {X Y p} a := by
    refine Prod.ext (dgComp_dgId R a.1) (Prod.ext (dgComp_dgId R a.2.1) ?_)
    change p.negOnePow • dgComp R (F.dgMap p a.1) (0 : DGHom R (0 - 1) _ _) _ +
      dgComp R a.2.2 (dgId R Y.tgt) _ = a.2.2
    rw [dgComp_zero, smul_zero, zero_add, dgComp_dgId]

/- The mapping path category of a DG functor is a DG category. -/
instance instDGCategory : DGCategory R (MappingPath F) := (data F).toDGCategory

lemma d_eq {X Y : MappingPath F} {i j : ℤ} (h : i + 1 = j) (a : Hom X Y i) :
    ((dgHomComplex R X Y).d i j).hom a = homD X Y h a :=
  homComplex_d X Y h a

lemma dgComp_eq {X Y Z : MappingPath F} {p q n : ℤ} (a : Hom X Y p) (b : Hom Y Z q)
    (h : p + q = n) :
    dgComp R (X := X) (Y := Y) (Z := Z) a b h = homComp X Y Z p q n h a b :=
  (data F).dgComp_toDGCategory a b h

lemma dgId_eq (X : MappingPath F) : dgId R X = ((dgId R X.src, dgId R X.tgt, 0) : Hom X X 0) :=
  (data F).dgId_toDGCategory X

variable (F)

/- The projection from the mapping path category of a DG functor from `A` to `B` to `A`, which
sends `(a, b, u)` to `a` and `(α, β, h)` to `α`. -/
def fst : EnrichedFunctor (Cochains R) (MappingPath F) A :=
  EnrichedFunctor.ofDGMap src (fun {X Y} n ↦ LinearMap.fst R (DGHom R n X.src Y.src) _)
    (fun {X Y} _ a ↦ congrArg Prod.fst (d_eq (X := X) (Y := Y) rfl a))
    (fun X ↦ congrArg Prod.fst (dgId_eq X))
    (fun {X Y Z _ _ _} a b h ↦ congrArg Prod.fst (dgComp_eq (X := X) (Y := Y) (Z := Z) a b h))

/- The projection from the mapping path category of a DG functor from `A` to `B` to `B`, which
sends `(a, b, u)` to `b` and `(α, β, h)` to `β`. -/
def snd : EnrichedFunctor (Cochains R) (MappingPath F) B :=
  EnrichedFunctor.ofDGMap tgt
    (fun {X Y} n ↦ LinearMap.fst R (DGHom R n X.tgt Y.tgt) _ ∘ₗ LinearMap.snd R _ _)
    (fun {X Y} n a ↦ congrArg (fun c : Hom X Y (n + 1) ↦ c.2.1) (d_eq (X := X) (Y := Y) rfl a))
    (fun X ↦ congrArg (fun c : Hom X X 0 ↦ c.2.1) (dgId_eq X))
    (fun {X Y Z _ _ n} a b h ↦ congrArg (fun c : Hom X Z n ↦ c.2.1)
      (dgComp_eq (X := X) (Y := Y) (Z := Z) a b h))

/- The object `(a, F a, 1)` of the mapping path category of a DG functor `F`. -/
def const (x : A) : MappingPath F := ⟨x, F.obj x, dgId R (F.obj x), isHomotopyEquiv_dgId _⟩

/- The DG functor from `A` to the mapping path category of a DG functor `F` from `A` to `B`, which
sends `a` to `(a, F a, 1)` and `α` to `(α, F(α), 0)`. -/
def incl : EnrichedFunctor (Cochains R) A (MappingPath F) :=
  EnrichedFunctor.ofDGMap (const F)
    (fun {x y} n ↦ LinearMap.prod LinearMap.id (LinearMap.prod (F.dgMap n) 0))
    (fun {x y} n a ↦ by
      have key : dgComp R (F.dgMap n a) (dgId R (F.obj y)) (by omega : n + 0 = n + 1 - 1) -
          dgComp R (dgId R (F.obj x)) (F.dgMap n a) (by omega : 0 + n = n + 1 - 1) -
            ((dgHomComplex R (F.obj x) (F.obj y)).d (n - 1) (n + 1 - 1)).hom 0 = 0 := by
        rw [dgComp_dgId_eq_castDeg, dgId_dgComp_eq_castDeg, sub_self, map_zero, sub_zero]
      refine Eq.trans ?_ (d_eq (X := const F x) (Y := const F y) rfl _).symm
      exact Prod.ext rfl (Prod.ext (F.dgMap_dgDifferential a) key.symm))
    (fun x ↦ by
      refine Eq.trans ?_ (dgId_eq (const F x)).symm
      exact Prod.ext rfl (Prod.ext (F.dgMap_dgId x) rfl))
    (fun {x y z p q n} a b h ↦ by
      have key : p.negOnePow • dgComp R (F.dgMap p a) (0 : DGHom R (q - 1) (F.obj y) (F.obj z))
          (by omega : p + (q - 1) = n - 1) +
            dgComp R (0 : DGHom R (p - 1) (F.obj x) (F.obj y)) (F.dgMap q b)
              (by omega : p - 1 + q = n - 1) = 0 := by
        rw [dgComp_zero, zero_dgComp, smul_zero, add_zero]
      refine Eq.trans ?_ (dgComp_eq (X := const F x) (Y := const F y) (Z := const F z) _ _ h).symm
      exact Prod.ext rfl (Prod.ext (F.dgMap_dgComp a b h) key.symm))

variable {F}

@[simp]
lemma fst_dgMap {X Y : MappingPath F} {n : ℤ} (a : Hom X Y n) :
    (fst F).dgMap (X := X) (Y := Y) n a = a.1 :=
  EnrichedFunctor.dgMap_apply (fst F) (X := X) (Y := Y) a

@[simp]
lemma snd_dgMap {X Y : MappingPath F} {n : ℤ} (a : Hom X Y n) :
    (snd F).dgMap (X := X) (Y := Y) n a = a.2.1 :=
  EnrichedFunctor.dgMap_apply (snd F) (X := X) (Y := Y) a

@[simp]
lemma incl_dgMap {x y : A} {n : ℤ} (a : DGHom R n x y) :
    (incl F).dgMap n a = ((a, F.dgMap n a, 0) : Hom (const F x) (const F y) n) :=
  EnrichedFunctor.dgMap_apply (incl F) a

variable (F) in
lemma incl_comp_fst : (incl F).comp (Cochains R) (fst F) = EnrichedFunctor.id (Cochains R) A :=
  dgFunctor_ext (fun _ ↦ rfl) (fun x y n a ↦ heq_of_eq (by
    rw [EnrichedFunctor.comp_dgMap, incl_dgMap, EnrichedFunctor.id_dgMap]
    exact fst_dgMap _))

variable (F) in
lemma incl_comp_snd : (incl F).comp (Cochains R) (snd F) = F :=
  dgFunctor_ext (fun _ ↦ rfl) (fun x y n a ↦ heq_of_eq (by
    rw [EnrichedFunctor.comp_dgMap, incl_dgMap]
    exact snd_dgMap _))

private lemma homD_eq_zero_iff {X Y : MappingPath F} {i j : ℤ} (h : i + 1 = j) (a : Hom X Y i) :
    homD X Y h a = 0 ↔ ((dgHomComplex R _ _).d i j).hom a.1 = 0 ∧
      ((dgHomComplex R _ _).d i j).hom a.2.1 = 0 ∧
      ((dgHomComplex R _ _).d (i - 1) i).hom a.2.2 =
        dgComp R (F.dgMap i a.1) Y.arrow (add_zero i) -
          dgComp R X.arrow a.2.1 (zero_add i) := by
  have key (m : ℤ) (hm : i = m) :
      dgComp R (F.dgMap i a.1) Y.arrow (by omega : i + 0 = m) -
          dgComp R X.arrow a.2.1 (by omega : 0 + i = m) -
          ((dgHomComplex R _ _).d (i - 1) m).hom a.2.2 = 0 ↔
        ((dgHomComplex R _ _).d (i - 1) i).hom a.2.2 =
          dgComp R (F.dgMap i a.1) Y.arrow (add_zero i) -
            dgComp R X.arrow a.2.1 (zero_add i) := by
    subst hm
    rw [sub_eq_zero, eq_comm]
  rw [Prod.ext_iff, Prod.ext_iff, ← key (j - 1) (by omega)]
  rfl

variable (F) in
/- For a DG functor `F` from `A` to `B`, the projection from the mapping path category of `F` to
`A` is a quasi-equivalence. -/
theorem isQuasiEquivalence_fst : (fst F).IsQuasiEquivalence := by
  refine isQuasiEquivalence_iff.2 ⟨fun X Y ↦ (quasiIso_iff_elements _).2 fun a b c hab hbc ↦ ?_,
    fun x ↦ ⟨const F x, ⟨Iso.refl _⟩⟩⟩
  have hX := X.isHomotopyEquiv
  obtain rfl : a = b - 1 := by omega
  constructor
  · intro (α : DGHom R b X.src Y.src) (hα : ((dgHomComplex R X.src Y.src).d b c).hom α = 0)
    obtain ⟨β, w, hβ, hw⟩ := hX.exists_dgComp_eq_add hab hbc
      (dgComp R (F.dgMap b α) Y.arrow (add_zero b)) (by
        rw [d_dgComp_arrow Y hbc α _ (add_zero c), hα, map_zero, zero_dgComp])
    refine ⟨((α, β, -w) : Hom X Y b), 0, ?_, ?_⟩
    · refine (d_eq hbc _).trans ((homD_eq_zero_iff hbc _).2 ⟨hα, hβ, ?_⟩)
      dsimp only
      rw [hw, map_neg]
      abel
    · exact (add_zero α).symm.trans (congrArg (α + ·) (map_zero _).symm)
  · intro (x : Hom X Y b) (y : DGHom R (b - 1) X.src Y.src) hx hxy
    obtain ⟨-, hβ, hh⟩ := (homD_eq_zero_iff hbc x).1 ((d_eq hbc x).symm.trans hx)
    obtain ⟨α, β, h⟩ := x
    replace hxy : α = ((dgHomComplex R X.src Y.src).d (b - 1) b).hom y := hxy
    dsimp only at hβ hh
    obtain ⟨β₀, hβ₀⟩ := hX.exists_d_eq_of_dgComp_eq hab hbc β
      (dgComp R (F.dgMap (b - 1) y) Y.arrow (add_zero _) - h) hβ (by
        rw [map_sub, d_dgComp_arrow Y hab y _ (add_zero b), ← hxy, hh]
        abel)
    obtain ⟨β₁, w, hβ₁, hw⟩ := hX.exists_dgComp_eq_add (by omega : b - 1 - 1 + 1 = b - 1) hab
      (dgComp R (F.dgMap (b - 1) y) Y.arrow (add_zero _) -
        dgComp R X.arrow β₀ (zero_add _) - h) (by
        rw [map_sub, map_sub, d_dgComp_arrow Y hab y _ (add_zero b),
          d_arrow_dgComp X hab β₀ _ (zero_add b), hβ₀, ← hxy, hh]
        abel)
    refine ⟨((y, β₀ + β₁, -w) : Hom X Y (b - 1)), (d_eq hab _).trans ?_⟩
    refine Prod.ext hxy.symm (Prod.ext ?_ ?_)
    · change ((dgHomComplex R X.tgt Y.tgt).d (b - 1) b).hom (β₀ + β₁) = β
      rw [map_add, hβ₀, hβ₁, add_zero]
    · change dgComp R (F.dgMap (b - 1) y) Y.arrow _ - dgComp R X.arrow (β₀ + β₁) _ -
        ((dgHomComplex R (F.obj X.src) Y.tgt).d (b - 1 - 1) (b - 1)).hom (-w) = h
      rw [dgComp_add, hw, map_neg]
      abel

variable (F) in
/- For a DG functor `F` from `A` to `B`, the DG functor `a ↦ (a, F a, 1)` from `A` to the mapping
path category of `F` is a quasi-equivalence. -/
theorem isQuasiEquivalence_incl : (incl F).IsQuasiEquivalence :=
  isQuasiEquivalence_of_comp_right (isQuasiEquivalence_fst F) (by
    rw [incl_comp_fst]
    exact EnrichedFunctor.isQuasiEquivalence_id)

private lemma isHomotopyEquiv_extend (X : MappingPath F) {y : B} {s : DGHom R 0 X.tgt y}
    (hs : IsHomotopyEquiv s) :
    let Y : MappingPath F :=
      ⟨X.src, y, dgComp R X.arrow s (add_zero 0), X.isHomotopyEquiv.comp hs⟩
    IsHomotopyEquiv (R := R) (x := X) (y := Y) ((dgId R X.src, s, 0) : Hom X Y 0) := by
  intro Y
  have key : ((dgHomComplex R (F.obj X.src) y).d (0 - 1) 0).hom 0 =
      dgComp R (F.dgMap 0 (dgId R X.src)) (dgComp R X.arrow s (add_zero 0)) (add_zero 0) -
        dgComp R X.arrow s (zero_add 0) := by
    rw [map_zero, F.dgMap_dgId, dgId_dgComp, sub_self]
  let a : DGHom R 0 X Y := ((dgId R X.src, s, 0) : Hom X Y 0)
  have hc : a ∈ dgCycles R X Y :=
    (mem_dgCycles R).2 ((d_eq (zero_add 1) _).trans ((homD_eq_zero_iff (zero_add 1) _).2
      ⟨dgDifferential_dgId R X.src, hs.d_eq_zero 1, key⟩))
  refine ⟨hc, ?_⟩
  have := (isQuasiEquivalence_fst F).isEquivalence_mapDGHomotopyCategory
  have : IsIso ((fst F).mapDGHomotopyCategory.map (DGHomotopyCategory.homOf R _ hc)) := by
    have h : (fst F).mapDGHomotopyCategory.map (DGHomotopyCategory.homOf R _ hc) =
        𝟙 (DGHomotopyCategory.of R X.src) := by
      rw [EnrichedFunctor.mapDGHomotopyCategory_map_homOf]
      exact (homOf_congr (fst_dgMap _) _ _).trans (DGHomotopyCategory.homOf_dgId R X.src)
    have h' : IsIso (𝟙 (DGHomotopyCategory.of R X.src)) := inferInstance
    rw [h]
    exact h'
  exact isIso_of_reflects_iso _ (fst F).mapDGHomotopyCategory

variable (F) in
/- For a DG functor `F` from `A` to `B`, the functor from the degree-zero homotopy category of the
mapping path category of `F` to that of `B` induced by the projection has the isomorphism lifting
property. -/
theorem isIsofibration_snd : IsIsofibration (snd F).mapDGHomotopyCategory := by
  intro X y e
  obtain ⟨X, rfl⟩ := DGHomotopyCategory.of_surjective R X
  obtain ⟨y, rfl⟩ := DGHomotopyCategory.of_surjective R y
  obtain ⟨s, hs, hse⟩ := exists_isHomotopyEquiv (x := X.tgt) e
  have h := X.isHomotopyEquiv_extend hs
  have := h.2
  refine ⟨DGHomotopyCategory.of R _, asIso (DGHomotopyCategory.homOf R _ h.1), rfl, ?_⟩
  refine Iso.ext ((Category.comp_id _).trans (Eq.trans ?_ hse))
  exact ((snd F).mapDGHomotopyCategory_map_homOf _ h.1).trans (homOf_congr (snd_dgMap _) _ _)

end MappingPath

/- Every DG functor between small DG categories over a commutative ring is a quasi-equivalence
followed by a fibration, that is, a DG functor which is surjective on Hom complexes and has the
isomorphism lifting property on degree-zero homotopy categories. -/
theorem exists_factorization {k : Type v} [CommRing k] {C D : DGCat k} (f : C ⟶ D) :
    ∃ (E : DGCat k) (i : C ⟶ E) (p : E ⟶ D),
      EnrichedFunctor.IsQuasiEquivalence i ∧ IsFibration p ∧ i ≫ p = f :=
  ⟨DGCat.of k (MappingPath f), MappingPath.incl f, MappingPath.snd f,
    MappingPath.isQuasiEquivalence_incl f,
    ⟨fun X Y n b ↦ ⟨((0, b, 0) : MappingPath.Hom X Y n), rfl⟩, MappingPath.isIsofibration_snd f⟩,
    MappingPath.incl_comp_snd f⟩

end MathlibExt.CategoryTheory.DGFibrations
