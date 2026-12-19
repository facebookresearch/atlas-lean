/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Ring
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.AdjunctionHomMul

/-!
# Pointwise ring objects of functions

Let `X` be an object with a closed structure in a cartesian monoidal category `C`. The right
adjoint `ihom X` preserves finite products, so it is monoidal for
`Functor.Monoidal.ofChosenFiniteProducts (ihom X)`, and Mathlib transports monoid and group
objects along it (`Functor.monObjObj`, `Functor.addGrpObjObj`). For a monoid, additive group,
ring or commutative ring object `R`, this gives the pointwise structure of the same kind on the
object of functions `(ihom X).obj R`. Uncurrying identifies the generalized elements
`T ⟶ (ihom X).obj R` with the morphisms `X ⊗ T ⟶ R`, and sums, products, units and inverses are
computed there: `uncurry (f * g) = uncurry f * uncurry g`, `uncurry 1 = 1`,
`uncurry (f + g) = uncurry f + uncurry g`, `uncurry 0 = 0` and `uncurry (-f) = -uncurry f`.
These structures are scoped instances of `CategoryTheory.MonoidalClosed.Pointwise`, as Mathlib
scopes its transported structures on `F.obj X` in `CategoryTheory.Obj`.

For a ring object `R`, the constant functions `const X R : R ⟶ (ihom X).obj R`, precomposition
`(pre h).app R` along `h : Y ⟶ X`, postcomposition `(ihom X).map φ` along a ring morphism `φ`,
and evaluation `evalAt p R` at a global element `p : 𝟙_ C ⟶ X` are ring morphisms; they are
recognized by `IsRingHom.ofPointLaws`, which checks a ring morphism on generalized elements.

Only `Closed X` (and `Closed Y` for precomposition) is assumed: the category need not be monoidal
closed, and no limits are used.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped AddMonObj MonObj RingObj

namespace CategoryTheory.MonoidalClosed

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

section Structures

variable (X : C) [Closed X] (R : C)

/-- For an object `X` with a closed structure and a monoid object `R`, the pointwise monoid
object structure on `(ihom X).obj R`: Mathlib's monoid `Functor.monObjObj` transported along
`ihom X` with its finite-product monoidal structure `Functor.Monoidal.ofChosenFiniteProducts`,
with unit `ε ≫ (ihom X).map η` and multiplication `μ ≫ (ihom X).map μ`. It is a scoped instance
of `CategoryTheory.MonoidalClosed.Pointwise`. -/
@[instance_reducible]
def monObj [MonObj R] : MonObj ((ihom X).obj R) :=
  letI : (ihom X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts (ihom X)
  Functor.monObjObj (F := ihom X) (X := R)

/-- For an object `X` with a closed structure and an additive group object `R`, the pointwise
additive group object structure on `(ihom X).obj R`: Mathlib's additive group
`Functor.addGrpObjObj` transported along `ihom X` with its finite-product monoidal structure
`Functor.Monoidal.ofChosenFiniteProducts`, with zero `ε ≫ (ihom X).map ζ`, addition
`μ ≫ (ihom X).map σ` and negation `(ihom X).map ι`. It is a scoped instance of
`CategoryTheory.MonoidalClosed.Pointwise`. -/
@[instance_reducible]
def addGrpObj [AddGrpObj R] : AddGrpObj ((ihom X).obj R) :=
  letI : (ihom X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts (ihom X)
  Functor.addGrpObjObj (F := ihom X) (G := R)

scoped[CategoryTheory.MonoidalClosed.Pointwise] attribute [instance] monObj addGrpObj

open scoped CategoryTheory.MonoidalClosed.Pointwise

variable {X R}

/-- Uncurrying sends the pointwise product of generalized elements `f g : T ⟶ (ihom X).obj R` to
the product `uncurry f * uncurry g` in the monoid `X ⊗ T ⟶ R`. -/
@[simp]
theorem uncurry_mul [MonObj R] {T : C} (f g : T ⟶ (ihom X).obj R) :
    uncurry (f * g) = uncurry f * uncurry g :=
  letI : (ihom X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts (ihom X)
  (ihom.adjunction X).homEquiv_symm_mul f g

/-- Uncurrying sends the unit of `T ⟶ (ihom X).obj R` to the unit of `X ⊗ T ⟶ R`. -/
@[simp]
theorem uncurry_one [MonObj R] (T : C) : uncurry (1 : T ⟶ (ihom X).obj R) = 1 :=
  (MulEquiv.mk' ((ihom.adjunction X).homEquiv T R).symm fun f g ↦ uncurry_mul f g).map_one

/-- Uncurrying sends the pointwise sum of generalized elements `f g : T ⟶ (ihom X).obj R` to the
sum `uncurry f + uncurry g` in the group `X ⊗ T ⟶ R`. -/
@[simp]
theorem uncurry_add [AddGrpObj R] {T : C} (f g : T ⟶ (ihom X).obj R) :
    uncurry (f + g) = uncurry f + uncurry g := by
  let : (ihom X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts (ihom X)
  apply curry_injective
  rw [curry_uncurry, curry_eq, Functor.map_add', AddMonObj.comp_add, ← curry_eq, ← curry_eq,
    curry_uncurry, curry_uncurry]

/-- Uncurrying sends the zero of `T ⟶ (ihom X).obj R` to the zero of `X ⊗ T ⟶ R`. -/
@[simp]
theorem uncurry_zero [AddGrpObj R] (T : C) : uncurry (0 : T ⟶ (ihom X).obj R) = 0 :=
  (AddEquiv.mk' ((ihom.adjunction X).homEquiv T R).symm fun f g ↦ uncurry_add f g).map_zero

/-- Uncurrying sends the pointwise negative of `f : T ⟶ (ihom X).obj R` to `-uncurry f`. -/
@[simp]
theorem uncurry_neg [AddGrpObj R] {T : C} (f : T ⟶ (ihom X).obj R) :
    uncurry (-f) = -uncurry f :=
  eq_neg_of_add_eq_zero_left (by rw [← uncurry_add, neg_add_cancel, uncurry_zero])

/-- Uncurrying sends the pointwise difference of `f g : T ⟶ (ihom X).obj R` to
`uncurry f - uncurry g`. -/
@[simp]
theorem uncurry_sub [AddGrpObj R] {T : C} (f g : T ⟶ (ihom X).obj R) :
    uncurry (f - g) = uncurry f - uncurry g := by
  rw [sub_eq_add_neg, uncurry_add, uncurry_neg, ← sub_eq_add_neg]

end Structures

open scoped CategoryTheory.MonoidalClosed.Pointwise

section Commutative

variable [BraidedCategory C] (X : C) [Closed X] (R : C)

/-- For a commutative additive group object `R`, the pointwise addition on `(ihom X).obj R` is
commutative. -/
theorem isCommAddMonObj [AddGrpObj R] [IsCommAddMonObj R] :
    IsCommAddMonObj ((ihom X).obj R) :=
  (isCommAddMonObj_iff_isAddCommutative _).2 fun _ ↦ ⟨⟨fun f g ↦ uncurry_injective (by
    rw [uncurry_add, uncurry_add]
    exact ((isCommAddMonObj_iff_isAddCommutative R).1 inferInstance _).is_comm.comm _ _)⟩⟩

/-- For a commutative monoid object `R`, the pointwise multiplication on `(ihom X).obj R` is
commutative. -/
theorem isCommMonObj [MonObj R] [IsCommMonObj R] : IsCommMonObj ((ihom X).obj R) :=
  (isCommMonObj_iff_isMulCommutative _).2 fun _ ↦ ⟨⟨fun f g ↦ uncurry_injective (by
    rw [uncurry_mul, uncurry_mul]
    exact ((isCommMonObj_iff_isMulCommutative R).1 inferInstance _).is_comm.comm _ _)⟩⟩

scoped[CategoryTheory.MonoidalClosed.Pointwise] attribute [instance] isCommAddMonObj isCommMonObj

/-- For a ring object `R`, the pointwise ring object structure on `(ihom X).obj R`, whose additive
group is `addGrpObj X R` and whose monoid is `monObj X R`. It is a scoped instance of
`CategoryTheory.MonoidalClosed.Pointwise`. -/
@[instance_reducible]
def ringObj [RingObj R] : RingObj ((ihom X).obj R) where
  mul_add := (mul_add_iff _).2 fun _ a b c ↦ uncurry_injective (by
    simp only [uncurry_mul, uncurry_add, mul_add])
  add_mul := (add_mul_iff _).2 fun _ a b c ↦ uncurry_injective (by
    simp only [uncurry_mul, uncurry_add, add_mul])

scoped[CategoryTheory.MonoidalClosed.Pointwise] attribute [instance] ringObj

/-- For a commutative ring object `R`, the commutative ring object structure on `(ihom X).obj R`
given by the pointwise ring object `ringObj X R`, whose multiplication is commutative by
`isCommMonObj X R`. It is a scoped instance of `CategoryTheory.MonoidalClosed.Pointwise`. -/
@[instance_reducible]
def commRingObj [CommRingObj R] : CommRingObj ((ihom X).obj R) where

scoped[CategoryTheory.MonoidalClosed.Pointwise] attribute [instance] commRingObj

end Commutative

/-- Construct a ring-morphism witness for `f : M ⟶ N` from the preservation of `1`, products and
sums of generalized elements: `1 ≫ f = 1`, `(a * b) ≫ f = (a ≫ f) * (b ≫ f)` and
`(a + b) ≫ f = (a ≫ f) + (b ≫ f)` for all `a b : T ⟶ M`. Preservation of zero follows from
preservation of sums and additive cancellation. -/
theorem _root_.CategoryTheory.IsRingHom.ofPointLaws [BraidedCategory C] {M N : C} [RingObj M]
    [RingObj N] (f : M ⟶ N) (h1 : ∀ T : C, (1 : T ⟶ M) ≫ f = 1)
    (hmul : ∀ {T : C} (a b : T ⟶ M), (a * b) ≫ f = (a ≫ f) * (b ≫ f))
    (hadd : ∀ {T : C} (a b : T ⟶ M), (a + b) ≫ f = (a ≫ f) + (b ≫ f)) : IsRingHom f where
  one_hom := by simpa only [Hom.one_def, toUnit_unit, Category.id_comp] using h1 (𝟙_ C)
  mul_hom := by
    have h := hmul (fst M M) (snd M M)
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp] at h
    rw [h, Hom.mul_def, lift_fst_comp_snd_comp]
  zero_hom := by
    have h0 : (0 : 𝟙_ C ⟶ M) ≫ f = 0 :=
      add_left_cancel (a := (0 : 𝟙_ C ⟶ M) ≫ f) (by rw [← hadd, add_zero, add_zero])
    simpa only [Hom.zero_def, toUnit_unit, Category.id_comp] using h0
  add_hom := by
    have h := hadd (fst M M) (snd M M)
    rw [Hom.add_def, lift_fst_snd, Category.id_comp] at h
    rw [h, Hom.add_def, lift_fst_comp_snd_comp]

section Constants

variable (X : C) [Closed X] (R : C)

/-- The constant-function morphism `R ⟶ (ihom X).obj R`: the transpose `curry (snd X R)` of the
projection `X ⊗ R ⟶ R`, which sends `r` to the function `x ↦ r`. -/
def const : R ⟶ (ihom X).obj R :=
  curry (snd X R)

variable {X R} in
/-- A generalized element `r : T ⟶ R` gives the function `x ↦ r` with parameters `T`:
`uncurry (r ≫ const X R) = snd X T ≫ r`. -/
@[simp]
theorem uncurry_comp_const {T : C} (r : T ⟶ R) : uncurry (r ≫ const X R) = snd X T ≫ r := by
  rw [const, uncurry_natural_left, uncurry_curry, whiskerLeft_snd]

end Constants

section Evaluation

variable {X : C} [Closed X]

/-- Evaluation `(ihom X).obj R ⟶ R` at a global element `p : 𝟙_ C ⟶ X`: the composite
`lift (toUnit _ ≫ p) (𝟙 _) ≫ (ihom.ev X).app R`, which sends `f` to `f p`. -/
def evalAt (p : 𝟙_ C ⟶ X) (R : C) : (ihom X).obj R ⟶ R :=
  lift (toUnit _ ≫ p) (𝟙 _) ≫ (ihom.ev X).app R

/-- Evaluating a generalized element `f : T ⟶ (ihom X).obj R` at the global element `p` is
`lift (toUnit T ≫ p) (𝟙 T) ≫ uncurry f`, the value of `uncurry f` at `p` with parameters `T`. -/
theorem comp_evalAt (p : 𝟙_ C ⟶ X) {R T : C} (f : T ⟶ (ihom X).obj R) :
    f ≫ evalAt p R = lift (toUnit T ≫ p) (𝟙 T) ≫ uncurry f := by
  rw [evalAt, uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc, comp_lift,
    Category.comp_id, ← Category.assoc, toUnit_unique (f ≫ toUnit _) (toUnit T)]

/-- Evaluation at a global element is natural: `(ihom X).map g ≫ evalAt p Z = evalAt p Y ≫ g`. -/
@[reassoc (attr := simp)]
theorem map_comp_evalAt (p : 𝟙_ C ⟶ X) {Y Z : C} (g : Y ⟶ Z) :
    (ihom X).map g ≫ evalAt p Z = evalAt p Y ≫ g := by
  rw [comp_evalAt, uncurry_ihom_map, evalAt, Category.assoc]

end Evaluation

section Morphisms

variable [BraidedCategory C] (X : C) [Closed X] (R : C) [RingObj R]

/-- The ring isomorphism `uncurry : (T ⟶ (ihom X).obj R) ≃+* (X ⊗ T ⟶ R)` from the pointwise
ring of a ring object `R`, with inverse `curry`. -/
@[simps]
def uncurryRingEquiv (T : C) : (T ⟶ (ihom X).obj R) ≃+* (X ⊗ T ⟶ R) where
  toFun := uncurry
  invFun := curry
  left_inv := curry_uncurry
  right_inv := uncurry_curry
  map_mul' := uncurry_mul
  map_add' := uncurry_add

/-- The constant functions form a ring morphism `R ⟶ (ihom X).obj R`. -/
instance : IsRingHom (const X R) :=
  IsRingHom.ofPointLaws _ (fun _ ↦ uncurry_injective (by simp))
    (fun _ _ ↦ uncurry_injective (by simp [MonObj.comp_mul]))
    (fun _ _ ↦ uncurry_injective (by simp [AddMonObj.comp_add]))

/-- Precomposition `(pre h).app R : (ihom X).obj R ⟶ (ihom Y).obj R` along `h : Y ⟶ X`, which
sends `f` to `f ∘ h`, is a ring morphism. -/
instance {Y : C} [Closed Y] (h : Y ⟶ X) : IsRingHom ((pre h).app R) :=
  IsRingHom.ofPointLaws _
    (fun _ ↦ uncurry_injective (by simp [uncurry_pre_app, MonObj.comp_one]))
    (fun _ _ ↦ uncurry_injective (by simp [uncurry_pre_app, MonObj.comp_mul]))
    (fun _ _ ↦ uncurry_injective (by simp [uncurry_pre_app, AddMonObj.comp_add]))

/-- Postcomposition `(ihom X).map φ` with a ring morphism `φ : R ⟶ S`, which sends `f` to
`φ ∘ f`, is a ring morphism. -/
instance {S : C} [RingObj S] (φ : R ⟶ S) [IsRingHom φ] : IsRingHom ((ihom X).map φ) :=
  IsRingHom.ofPointLaws _ (fun _ ↦ uncurry_injective (by simp))
    (fun _ _ ↦ uncurry_injective (by simp [uncurry_natural_right, MonObj.mul_comp]))
    (fun _ _ ↦ uncurry_injective (by simp [uncurry_natural_right, AddMonObj.add_comp]))

/-- Evaluation at a global element `p : 𝟙_ C ⟶ X` is a ring morphism `(ihom X).obj R ⟶ R`. -/
instance (p : 𝟙_ C ⟶ X) : IsRingHom (evalAt p R) :=
  IsRingHom.ofPointLaws _ (fun _ ↦ by rw [comp_evalAt, uncurry_one, MonObj.comp_one])
    (fun _ _ ↦ by rw [comp_evalAt, comp_evalAt, comp_evalAt, uncurry_mul, MonObj.comp_mul])
    (fun _ _ ↦ by rw [comp_evalAt, comp_evalAt, comp_evalAt, uncurry_add, AddMonObj.comp_add])

end Morphisms

end CategoryTheory.MonoidalClosed
