/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Module
public import Mathlib.Algebra.LieRinehartAlgebra.Defs

/-!
# Internal Lie–Rinehart algebras

In a braided cartesian monoidal category, an internal Lie–Rinehart ring over a commutative ring
object `A` (`IsLieRinehartRing`) is an internal `A`-module `L` with a bracket `L ⊗ L ⟶ L` and an
anchor `L ⊗ A ⟶ A` satisfying, at all generalized elements, the laws of a Lie ring, of a Lie ring
module of functions, and of Mathlib's `LieRinehartRing`. An internal Lie–Rinehart algebra over an
internal ring map `i : R ⟶ A` (`IsLieRinehartAlgebra`) moreover has an anchor that kills every
`r ≫ i`; its bracket and anchor are then `R`-bilinear.

At every stage `T`, the generalized elements carry the corresponding Mathlib structures on the type
synonyms `Sections` and `Functions`: a `LieRinehartRing (T ⟶ A) (T ⟶ L)` and, for commutative `R`,
a `LieRinehartAlgebra (T ⟶ R) (T ⟶ A) (T ⟶ L)`.

The laws of an internal Lie–Rinehart ring are equivalent to equalities of morphisms out of the
products of their variables, collected in `LieRinehartEquations`
(`isLieRinehartRing_iff_lieRinehartEquations`). These are the ring laws only. An internal
Lie–Rinehart algebra over `i` also needs its anchor to kill the image of `R`, the further equality
`lift (fst L R) (snd L R ≫ i) ≫ anchor = 0` of morphisms `L ⊗ R ⟶ A`; `isLieRinehartAlgebra_iff`
gives the full criterion. Every internal module carries the abelian structure with zero bracket and
zero anchor (`IsLieRinehartAlgebra.zero`).

## References

* [G. S. Rinehart, *Differential forms on general commutative algebras*, Trans. Amer. Math. Soc.
  108 (1963), 195–222]
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section Laws

variable {R A : C} [RingObj R] [CommRingObj A]

/-- An internal Lie–Rinehart ring over a commutative ring object `A`: an internal `A`-module `L`
with a bracket `bracket : L ⊗ L ⟶ L` and an anchor `anchor : L ⊗ A ⟶ A`, writing
`⁅x, y⁆ = lift x y ≫ bracket` and `x(a) = lift x a ≫ anchor`, such that for all generalized
elements `x y z : T ⟶ L` and `a b : T ⟶ A`:
the bracket is biadditive, alternating (`⁅x, x⁆ = 0`) and satisfies the Jacobi identity
`⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆`; the anchor is biadditive and is a Lie action,
`x(y(a)) = ⁅x, y⁆(a) + y(x(a))`; and `(a • x)(b) = a * x(b)`, `x(a * b) = a * x(b) + x(a) * b`,
`⁅x, a • y⁆ = a • ⁅x, y⁆ + x(a) • y`. -/
structure IsLieRinehartRing (L : C) [ModuleObj A L] (bracket : L ⊗ L ⟶ L)
    (anchor : L ⊗ A ⟶ A) : Prop where
  /-- The bracket is additive in its first argument. -/
  add_lie : ∀ {T : C} (x y z : T ⟶ L),
    lift (x + y) z ≫ bracket = lift x z ≫ bracket + lift y z ≫ bracket
  /-- The bracket is additive in its second argument. -/
  lie_add : ∀ {T : C} (x y z : T ⟶ L),
    lift x (y + z) ≫ bracket = lift x y ≫ bracket + lift x z ≫ bracket
  /-- The bracket is alternating. -/
  lie_self : ∀ {T : C} (x : T ⟶ L), lift x x ≫ bracket = 0
  /-- The Jacobi identity, in Leibniz form. -/
  leibniz_lie : ∀ {T : C} (x y z : T ⟶ L),
    lift x (lift y z ≫ bracket) ≫ bracket =
      lift (lift x y ≫ bracket) z ≫ bracket + lift y (lift x z ≫ bracket) ≫ bracket
  /-- The anchor is additive in the section. -/
  anchor_add_left : ∀ {T : C} (x y : T ⟶ L) (a : T ⟶ A),
    lift (x + y) a ≫ anchor = lift x a ≫ anchor + lift y a ≫ anchor
  /-- The anchor is additive in the function. -/
  anchor_add_right : ∀ {T : C} (x : T ⟶ L) (a b : T ⟶ A),
    lift x (a + b) ≫ anchor = lift x a ≫ anchor + lift x b ≫ anchor
  /-- The anchor is a Lie action of the bracket on functions. -/
  anchor_leibniz_lie : ∀ {T : C} (x y : T ⟶ L) (a : T ⟶ A),
    lift x (lift y a ≫ anchor) ≫ anchor =
      lift (lift x y ≫ bracket) a ≫ anchor + lift y (lift x a ≫ anchor) ≫ anchor
  /-- The anchor is `A`-linear in the section. -/
  anchor_smul_left : ∀ {T : C} (a b : T ⟶ A) (x : T ⟶ L),
    lift (a • x) b ≫ anchor = a * (lift x b ≫ anchor)
  /-- Each section acts on functions by a derivation. -/
  anchor_mul : ∀ {T : C} (x : T ⟶ L) (a b : T ⟶ A),
    lift x (a * b) ≫ anchor = a * (lift x b ≫ anchor) + (lift x a ≫ anchor) * b
  /-- The bracket satisfies the anchored Leibniz rule. -/
  lie_smul : ∀ {T : C} (x y : T ⟶ L) (a : T ⟶ A),
    lift x (a • y) ≫ bracket = a • (lift x y ≫ bracket) + (lift x a ≫ anchor) • y

/-- An internal Lie–Rinehart algebra over an internal ring map `i : R ⟶ A` into a commutative ring
object: an internal Lie–Rinehart ring `(L, bracket, anchor)` over `A` (`IsLieRinehartRing`) whose
anchor kills the image of `R`: `x(r ≫ i) = 0` for all generalized `x : T ⟶ L` and `r : T ⟶ R`. -/
structure IsLieRinehartAlgebra (i : R ⟶ A) [IsRingHom i] (L : C) [ModuleObj A L]
    (bracket : L ⊗ L ⟶ L) (anchor : L ⊗ A ⟶ A) : Prop
    extends IsLieRinehartRing L bracket anchor where
  /-- The anchor kills the image of the scalars. -/
  anchor_algebraMap : ∀ {T : C} (x : T ⟶ L) (r : T ⟶ R), lift x (r ≫ i) ≫ anchor = 0

namespace IsLieRinehartRing

variable {L : C} [ModuleObj A L] {bracket : L ⊗ L ⟶ L} {anchor : L ⊗ A ⟶ A}

/-- The generalized sections `T ⟶ L` at stage `T` of an internal Lie–Rinehart ring, carrying the
stage-wise structures `⁅x, y⁆ = lift x y ≫ bracket` and `⁅x, a⁆ = lift x a ≫ anchor`. -/
def Sections (_h : IsLieRinehartRing L bracket anchor) (T : C) : Type v := T ⟶ L

/-- The generalized functions `T ⟶ A` at stage `T` of an internal Lie–Rinehart ring, on which its
sections act through the anchor. -/
def Functions (_h : IsLieRinehartRing L bracket anchor) (T : C) : Type v := T ⟶ A

variable (h : IsLieRinehartRing L bracket anchor) (T : C)

/-- The generalized functions form the commutative ring of generalized elements of `A`. -/
instance : CommRing (h.Functions T) := inferInstanceAs (CommRing (T ⟶ A))

/-- The generalized sections form the additive group of generalized elements of `L`. -/
instance : AddCommGroup (h.Sections T) := inferInstanceAs (AddCommGroup (T ⟶ L))

/-- The generalized functions act on the generalized sections through the action of `A` on `L`. -/
instance : Module (h.Functions T) (h.Sections T) := ModuleObj.Hom.module (R := A) (M := L) T

/-- The stage-wise bracket `⁅x, y⁆ = lift x y ≫ bracket` of generalized sections. -/
instance : Bracket (h.Sections T) (h.Sections T) where
  bracket x y := lift (show T ⟶ L from x) (show T ⟶ L from y) ≫ bracket

/-- The stage-wise action `⁅x, a⁆ = lift x a ≫ anchor` of generalized sections on functions. -/
instance : Bracket (h.Sections T) (h.Functions T) where
  bracket x a := lift (show T ⟶ L from x) (show T ⟶ A from a) ≫ anchor

/-- At every stage `T`, the internal bracket makes the generalized sections a Lie ring. -/
instance : LieRing (h.Sections T) where
  add_lie := h.add_lie
  lie_add := h.lie_add
  lie_self := h.lie_self
  leibniz_lie := h.leibniz_lie

/-- At every stage `T`, the anchor makes the generalized functions a module over the Lie ring of
generalized sections. -/
instance : LieRingModule (h.Sections T) (h.Functions T) where
  add_lie := h.anchor_add_left
  lie_add := h.anchor_add_right
  leibniz_lie := h.anchor_leibniz_lie

/-- At every stage `T`, an internal Lie–Rinehart ring gives a Lie–Rinehart ring of generalized
functions and generalized sections. -/
instance : LieRinehartRing (h.Functions T) (h.Sections T) where
  lie_smul_eq_mul' := h.anchor_smul_left
  leibniz_mul_right' := h.anchor_mul
  leibniz_smul_right' := h.lie_smul

/-- The stage-wise bracket of generalized sections is the internal bracket. -/
lemma sections_lie (x y : h.Sections T) :
    ⁅x, y⁆ = (lift (show T ⟶ L from x) (show T ⟶ L from y) ≫ bracket : T ⟶ L) := rfl

/-- The stage-wise action of generalized sections on generalized functions is the anchor. -/
lemma sections_lie_functions (x : h.Sections T) (a : h.Functions T) :
    ⁅x, a⁆ = (lift (show T ⟶ L from x) (show T ⟶ A from a) ≫ anchor : T ⟶ A) := rfl

variable {T}

include h in
/-- The internal bracket is antisymmetric: `⁅y, x⁆ = -⁅x, y⁆`. -/
lemma lie_skew (x y : T ⟶ L) : lift y x ≫ bracket = -(lift x y ≫ bracket) :=
  neg_eq_iff_eq_neg.mp (_root_.lie_skew (L := h.Sections T) x y)

include h in
/-- The internal bracket satisfies the cyclic Jacobi identity
`⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0`. -/
lemma jacobi (x y z : T ⟶ L) :
    lift x (lift y z ≫ bracket) ≫ bracket + lift y (lift z x ≫ bracket) ≫ bracket +
      lift z (lift x y ≫ bracket) ≫ bracket = 0 :=
  _root_.lie_jacobi (L := h.Sections T) x y z

end IsLieRinehartRing

namespace IsLieRinehartAlgebra

variable {i : R ⟶ A} [IsRingHom i] {L : C} [ModuleObj A L] {bracket : L ⊗ L ⟶ L}
  {anchor : L ⊗ A ⟶ A}

/-- The generalized sections `T ⟶ L` at stage `T` of an internal Lie–Rinehart algebra over
`i : R ⟶ A`, carrying the stage-wise Lie algebra over the generalized scalars `T ⟶ R`. -/
def Sections (_hA : IsLieRinehartAlgebra i L bracket anchor) (T : C) : Type v := T ⟶ L

/-- The generalized functions `T ⟶ A` at stage `T` of an internal Lie–Rinehart algebra over
`i : R ⟶ A`, an algebra over the generalized scalars `T ⟶ R` through `r ↦ r ≫ i`. -/
def Functions (_hA : IsLieRinehartAlgebra i L bracket anchor) (T : C) : Type v := T ⟶ A

variable (hA : IsLieRinehartAlgebra i L bracket anchor) (T : C)

/-- The generalized functions form the commutative ring of generalized elements of `A`. -/
instance : CommRing (hA.Functions T) :=
  inferInstanceAs (CommRing (hA.toIsLieRinehartRing.Functions T))

/-- The generalized sections form the Lie ring of the underlying internal Lie–Rinehart ring. -/
instance : LieRing (hA.Sections T) :=
  inferInstanceAs (LieRing (hA.toIsLieRinehartRing.Sections T))

/-- The generalized functions act on the generalized sections through the action of `A` on `L`. -/
instance : Module (hA.Functions T) (hA.Sections T) :=
  inferInstanceAs
    (Module (hA.toIsLieRinehartRing.Functions T) (hA.toIsLieRinehartRing.Sections T))

/-- The generalized sections act on the generalized functions through the anchor. -/
instance : LieRingModule (hA.Sections T) (hA.Functions T) :=
  inferInstanceAs
    (LieRingModule (hA.toIsLieRinehartRing.Sections T) (hA.toIsLieRinehartRing.Functions T))

/-- The stage-wise Lie–Rinehart ring of the underlying internal Lie–Rinehart ring. -/
instance : LieRinehartRing (hA.Functions T) (hA.Sections T) :=
  inferInstanceAs
    (LieRinehartRing (hA.toIsLieRinehartRing.Functions T) (hA.toIsLieRinehartRing.Sections T))

variable {T}

include hA in
/-- The internal bracket is `R`-linear in its second argument: `⁅x, i(r) • y⁆ = i(r) • ⁅x, y⁆`. -/
lemma lie_algebraMap_smul (x y : T ⟶ L) (r : T ⟶ R) :
    lift x ((r ≫ i) • y) ≫ bracket = (r ≫ i) • (lift x y ≫ bracket) := by
  rw [hA.lie_smul, hA.anchor_algebraMap, zero_smul, add_zero]

include hA in
/-- The internal bracket is `R`-linear in its first argument: `⁅i(r) • x, y⁆ = i(r) • ⁅x, y⁆`. -/
lemma algebraMap_smul_lie (x y : T ⟶ L) (r : T ⟶ R) :
    lift ((r ≫ i) • x) y ≫ bracket = (r ≫ i) • (lift x y ≫ bracket) := by
  rw [hA.lie_skew, hA.lie_algebraMap_smul, hA.lie_skew y x, smul_neg]

include hA in
/-- The anchor is `R`-linear in the function: `x(i(r) * a) = i(r) * x(a)`. -/
lemma anchor_algebraMap_mul (x : T ⟶ L) (r : T ⟶ R) (a : T ⟶ A) :
    lift x ((r ≫ i) * a) ≫ anchor = (r ≫ i) * (lift x a ≫ anchor) := by
  rw [hA.anchor_mul, hA.anchor_algebraMap, zero_mul, add_zero]

variable (i L) in
/-- The abelian internal Lie–Rinehart algebra: for an internal ring map `i : R ⟶ A` into a
commutative ring object, any internal `A`-module `L` with the zero bracket and the zero anchor is an
internal Lie–Rinehart algebra over `i`. -/
lemma zero : IsLieRinehartAlgebra i L (0 : L ⊗ L ⟶ L) (0 : L ⊗ A ⟶ A) where
  add_lie _ _ _ := by simp only [AddMonObj.comp_zero, add_zero]
  lie_add _ _ _ := by simp only [AddMonObj.comp_zero, add_zero]
  lie_self _ := AddMonObj.comp_zero _
  leibniz_lie _ _ _ := by simp only [AddMonObj.comp_zero, add_zero]
  anchor_add_left _ _ _ := by simp only [AddMonObj.comp_zero, add_zero]
  anchor_add_right _ _ _ := by simp only [AddMonObj.comp_zero, add_zero]
  anchor_leibniz_lie _ _ _ := by simp only [AddMonObj.comp_zero, add_zero]
  anchor_smul_left _ _ _ := by simp only [AddMonObj.comp_zero, mul_zero]
  anchor_mul _ _ _ := by simp only [AddMonObj.comp_zero, mul_zero, zero_mul, add_zero]
  lie_smul _ _ _ := by simp only [AddMonObj.comp_zero, smul_zero, zero_smul, add_zero]
  anchor_algebraMap _ _ := AddMonObj.comp_zero _

end IsLieRinehartAlgebra

/-- For a commutative ring object `A` and an internal `A`-module `L`, the laws of an internal
Lie–Rinehart ring (`IsLieRinehartRing`) on `bracket` and `anchor`, each stated once as an
equality of morphisms out of the product of its variables. With `x = fst ≫ fst`, `y = fst ≫ snd`
and `z = snd` the three projections of a triple product, they read: on `(L ⊗ L) ⊗ L`,
`⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆`, `⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆` and
`⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆`; on `L`, `⁅𝟙, 𝟙⁆ = 0`; on `(L ⊗ L) ⊗ A`,
`(x + y)(z) = x(z) + y(z)`, `x(y(z)) = ⁅x, y⁆(z) + y(x(z))` and
`⁅x, z • y⁆ = z • ⁅x, y⁆ + x(z) • y`; on `(L ⊗ A) ⊗ A`, `x(y + z) = x(y) + x(z)` and
`x(y * z) = y * x(z) + x(y) * z`; on `(A ⊗ A) ⊗ L`, `(x • z)(y) = x * z(y)`. These are the
ring laws only: the scalar condition of an internal Lie–Rinehart algebra is the further equality of
`isLieRinehartAlgebra_iff`. -/
structure LieRinehartEquations (L : C) [ModuleObj A L] (bracket : L ⊗ L ⟶ L)
    (anchor : L ⊗ A ⟶ A) : Prop where
  /-- Additivity of the bracket in its first argument. -/
  add_lie :
    lift (fst (L ⊗ L) L ≫ fst L L + fst (L ⊗ L) L ≫ snd L L) (snd (L ⊗ L) L) ≫ bracket =
      lift (fst (L ⊗ L) L ≫ fst L L) (snd (L ⊗ L) L) ≫ bracket +
        lift (fst (L ⊗ L) L ≫ snd L L) (snd (L ⊗ L) L) ≫ bracket
  /-- Additivity of the bracket in its second argument. -/
  lie_add :
    lift (fst (L ⊗ L) L ≫ fst L L) (fst (L ⊗ L) L ≫ snd L L + snd (L ⊗ L) L) ≫ bracket =
      lift (fst (L ⊗ L) L ≫ fst L L) (fst (L ⊗ L) L ≫ snd L L) ≫ bracket +
        lift (fst (L ⊗ L) L ≫ fst L L) (snd (L ⊗ L) L) ≫ bracket
  /-- The bracket is alternating. -/
  lie_self : lift (𝟙 L) (𝟙 L) ≫ bracket = 0
  /-- The Jacobi identity, in Leibniz form. -/
  leibniz_lie :
    lift (fst (L ⊗ L) L ≫ fst L L)
        (lift (fst (L ⊗ L) L ≫ snd L L) (snd (L ⊗ L) L) ≫ bracket) ≫ bracket =
      lift (lift (fst (L ⊗ L) L ≫ fst L L) (fst (L ⊗ L) L ≫ snd L L) ≫ bracket)
          (snd (L ⊗ L) L) ≫ bracket +
        lift (fst (L ⊗ L) L ≫ snd L L)
          (lift (fst (L ⊗ L) L ≫ fst L L) (snd (L ⊗ L) L) ≫ bracket) ≫ bracket
  /-- Additivity of the anchor in the section. -/
  anchor_add_left :
    lift (fst (L ⊗ L) A ≫ fst L L + fst (L ⊗ L) A ≫ snd L L) (snd (L ⊗ L) A) ≫ anchor =
      lift (fst (L ⊗ L) A ≫ fst L L) (snd (L ⊗ L) A) ≫ anchor +
        lift (fst (L ⊗ L) A ≫ snd L L) (snd (L ⊗ L) A) ≫ anchor
  /-- Additivity of the anchor in the function. -/
  anchor_add_right :
    lift (fst (L ⊗ A) A ≫ fst L A) (fst (L ⊗ A) A ≫ snd L A + snd (L ⊗ A) A) ≫ anchor =
      lift (fst (L ⊗ A) A ≫ fst L A) (fst (L ⊗ A) A ≫ snd L A) ≫ anchor +
        lift (fst (L ⊗ A) A ≫ fst L A) (snd (L ⊗ A) A) ≫ anchor
  /-- The anchor is a Lie action. -/
  anchor_leibniz_lie :
    lift (fst (L ⊗ L) A ≫ fst L L)
        (lift (fst (L ⊗ L) A ≫ snd L L) (snd (L ⊗ L) A) ≫ anchor) ≫ anchor =
      lift (lift (fst (L ⊗ L) A ≫ fst L L) (fst (L ⊗ L) A ≫ snd L L) ≫ bracket)
          (snd (L ⊗ L) A) ≫ anchor +
        lift (fst (L ⊗ L) A ≫ snd L L)
          (lift (fst (L ⊗ L) A ≫ fst L L) (snd (L ⊗ L) A) ≫ anchor) ≫ anchor
  /-- `A`-linearity of the anchor in the section. -/
  anchor_smul_left :
    lift ((fst (A ⊗ A) L ≫ fst A A) • snd (A ⊗ A) L) (fst (A ⊗ A) L ≫ snd A A) ≫ anchor =
      (fst (A ⊗ A) L ≫ fst A A) * (lift (snd (A ⊗ A) L) (fst (A ⊗ A) L ≫ snd A A) ≫ anchor)
  /-- Each section acts on functions by a derivation. -/
  anchor_mul :
    lift (fst (L ⊗ A) A ≫ fst L A) ((fst (L ⊗ A) A ≫ snd L A) * snd (L ⊗ A) A) ≫ anchor =
      (fst (L ⊗ A) A ≫ snd L A) * (lift (fst (L ⊗ A) A ≫ fst L A) (snd (L ⊗ A) A) ≫ anchor) +
        (lift (fst (L ⊗ A) A ≫ fst L A) (fst (L ⊗ A) A ≫ snd L A) ≫ anchor) * snd (L ⊗ A) A
  /-- The anchored Leibniz rule for the bracket. -/
  lie_smul :
    lift (fst (L ⊗ L) A ≫ fst L L) (snd (L ⊗ L) A • (fst (L ⊗ L) A ≫ snd L L)) ≫ bracket =
      snd (L ⊗ L) A • (lift (fst (L ⊗ L) A ≫ fst L L) (fst (L ⊗ L) A ≫ snd L L) ≫ bracket) +
        (lift (fst (L ⊗ L) A ≫ fst L L) (snd (L ⊗ L) A) ≫ anchor) • (fst (L ⊗ L) A ≫ snd L L)

/-- The laws of an internal Lie–Rinehart ring (`IsLieRinehartRing`) on all generalized elements are
equivalent to the equalities of morphisms `LieRinehartEquations` at the generic elements: each law
is the instance of its equation at the product of its variables, and every instance is obtained
from the equation by substitution. The scalar condition of an internal Lie–Rinehart algebra is not
among them; see `isLieRinehartAlgebra_iff`. -/
theorem isLieRinehartRing_iff_lieRinehartEquations (L : C) [ModuleObj A L]
    (bracket : L ⊗ L ⟶ L) (anchor : L ⊗ A ⟶ A) :
    IsLieRinehartRing L bracket anchor ↔ LieRinehartEquations L bracket anchor := by
  constructor
  · intro h
    exact
      { add_lie := h.add_lie _ _ _
        lie_add := h.lie_add _ _ _
        lie_self := h.lie_self _
        leibniz_lie := h.leibniz_lie _ _ _
        anchor_add_left := h.anchor_add_left _ _ _
        anchor_add_right := h.anchor_add_right _ _ _
        anchor_leibniz_lie := h.anchor_leibniz_lie _ _ _
        anchor_smul_left := h.anchor_smul_left _ _ _
        anchor_mul := h.anchor_mul _ _ _
        lie_smul := h.lie_smul _ _ _ }
  · intro e
    refine
      { add_lie := fun x y z ↦ ?_
        lie_add := fun x y z ↦ ?_
        lie_self := fun x ↦ ?_
        leibniz_lie := fun x y z ↦ ?_
        anchor_add_left := fun x y a ↦ ?_
        anchor_add_right := fun x a b ↦ ?_
        anchor_leibniz_lie := fun x y a ↦ ?_
        anchor_smul_left := fun a b x ↦ ?_
        anchor_mul := fun x a b ↦ ?_
        lie_smul := fun x y a ↦ ?_ }
    · simpa only [AddMonObj.comp_add, comp_lift_assoc, comp_lift, lift_fst_assoc, lift_snd_assoc,
        lift_fst, lift_snd] using lift (lift x y) z ≫= e.add_lie
    · simpa only [AddMonObj.comp_add, comp_lift_assoc, comp_lift, lift_fst_assoc, lift_snd_assoc,
        lift_fst, lift_snd] using lift (lift x y) z ≫= e.lie_add
    · simpa only [comp_lift_assoc, Category.comp_id, AddMonObj.comp_zero] using x ≫= e.lie_self
    · simpa only [AddMonObj.comp_add, comp_lift_assoc, comp_lift, lift_fst_assoc, lift_snd_assoc,
        lift_fst, lift_snd] using lift (lift x y) z ≫= e.leibniz_lie
    · simpa only [AddMonObj.comp_add, comp_lift_assoc, comp_lift, lift_fst_assoc, lift_snd_assoc,
        lift_fst, lift_snd] using lift (lift x y) a ≫= e.anchor_add_left
    · simpa only [AddMonObj.comp_add, comp_lift_assoc, comp_lift, lift_fst_assoc, lift_snd_assoc,
        lift_fst, lift_snd] using lift (lift x a) b ≫= e.anchor_add_right
    · simpa only [AddMonObj.comp_add, comp_lift_assoc, comp_lift, lift_fst_assoc, lift_snd_assoc,
        lift_fst, lift_snd] using lift (lift x y) a ≫= e.anchor_leibniz_lie
    · simpa only [MonObj.comp_mul, ModObj.comp_smul, comp_lift_assoc, comp_lift, lift_fst_assoc,
        lift_snd_assoc, lift_fst, lift_snd] using lift (lift a b) x ≫= e.anchor_smul_left
    · simpa only [AddMonObj.comp_add, MonObj.comp_mul, comp_lift_assoc, comp_lift, lift_fst_assoc,
        lift_snd_assoc, lift_fst, lift_snd] using lift (lift x a) b ≫= e.anchor_mul
    · simpa only [AddMonObj.comp_add, ModObj.comp_smul, comp_lift_assoc, comp_lift,
        lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd] using lift (lift x y) a ≫= e.lie_smul

/-- A bracket and an anchor on an internal `A`-module `L` form an internal Lie–Rinehart algebra over
an internal ring map `i : R ⟶ A` into a commutative ring object iff they satisfy the ring laws
`LieRinehartEquations` and, in addition, the anchor kills the image of `R`:
`lift (fst L R) (snd L R ≫ i) ≫ anchor = 0` as one equality of morphisms `L ⊗ R ⟶ A`. -/
theorem isLieRinehartAlgebra_iff (i : R ⟶ A) [IsRingHom i] (L : C) [ModuleObj A L]
    (bracket : L ⊗ L ⟶ L) (anchor : L ⊗ A ⟶ A) :
    IsLieRinehartAlgebra i L bracket anchor ↔
      LieRinehartEquations L bracket anchor ∧ lift (fst L R) (snd L R ≫ i) ≫ anchor = 0 := by
  constructor
  · intro hA
    exact ⟨(isLieRinehartRing_iff_lieRinehartEquations L bracket anchor).1
      hA.toIsLieRinehartRing, hA.anchor_algebraMap _ _⟩
  · rintro ⟨e, h0⟩
    exact
      { toIsLieRinehartRing := (isLieRinehartRing_iff_lieRinehartEquations L bracket anchor).2 e
        anchor_algebraMap := fun x r ↦ by
          simpa only [comp_lift_assoc, lift_fst, lift_snd_assoc, AddMonObj.comp_zero] using
            lift x r ≫= h0 }

end Laws

section StageAlgebra

variable {R A : C} [CommRingObj R] [CommRingObj A]

namespace IsLieRinehartAlgebra

variable {i : R ⟶ A} [IsRingHom i] {L : C} [ModuleObj A L] {bracket : L ⊗ L ⟶ L}
  {anchor : L ⊗ A ⟶ A} (hA : IsLieRinehartAlgebra i L bracket anchor) (T : C)

/-- For a commutative ring object `R`, the generalized functions form an algebra over the
generalized scalars through the ring map `r ↦ r ≫ i`. -/
instance : Algebra (T ⟶ R) (hA.Functions T) :=
  RingHom.toAlgebra { IsMonHom.monoidHom i T, IsAddMonHom.addMonoidHom i T with }

/-- For a commutative ring object `R`, the structure map of the stage-wise algebra is
postcomposition with `i`. -/
lemma algebraMap_functions (r : T ⟶ R) :
    algebraMap (T ⟶ R) (hA.Functions T) r = (r ≫ i : T ⟶ A) := rfl

/-- For a commutative ring object `R`, the generalized scalars act on generalized sections through
`r ↦ r ≫ i`. -/
instance : Module (T ⟶ R) (hA.Sections T) :=
  Module.compHom (hA.Sections T) (algebraMap (T ⟶ R) (hA.Functions T))

/-- For a commutative ring object `R`, a generalized scalar `r : T ⟶ R` acts on generalized
functions as multiplication by `r ≫ i`. -/
lemma functions_smul (r : T ⟶ R) (a : hA.Functions T) :
    r • a = ((r ≫ i) * (show T ⟶ A from a) : T ⟶ A) := rfl

/-- For a commutative ring object `R`, a generalized scalar `r : T ⟶ R` acts on generalized
sections as `r ≫ i`. -/
lemma sections_smul (r : T ⟶ R) (x : hA.Sections T) :
    r • x = ((r ≫ i) • (show T ⟶ L from x) : T ⟶ L) := rfl

/-- For a commutative ring object `R`, the actions of generalized scalars and functions on
generalized sections are compatible. -/
instance : IsScalarTower (T ⟶ R) (hA.Functions T) (hA.Sections T) where
  smul_assoc r a x := mul_smul (r ≫ i) (show T ⟶ A from a) (show T ⟶ L from x)

/-- For a commutative ring object `R`, at every stage `T`, the generalized sections of an internal
Lie–Rinehart algebra over `i : R ⟶ A` form a Lie algebra over the generalized scalars `T ⟶ R`. -/
instance : LieAlgebra (T ⟶ R) (hA.Sections T) where
  lie_smul r x y := hA.lie_algebraMap_smul x y r

/-- For a commutative ring object `R`, at every stage `T`, the anchor is bilinear over the
generalized scalars `T ⟶ R`. -/
instance : LieModule (T ⟶ R) (hA.Sections T) (hA.Functions T) where
  smul_lie r x a := hA.anchor_smul_left (r ≫ i) a x
  lie_smul r x a := hA.anchor_algebraMap_mul x r a

/-- For a commutative ring object `R`, at every stage `T`, an internal Lie–Rinehart algebra over
`i : R ⟶ A` gives a Lie–Rinehart algebra over `T ⟶ R` of generalized functions `T ⟶ A` and
generalized sections `T ⟶ L`. -/
instance : LieRinehartAlgebra (T ⟶ R) (hA.Functions T) (hA.Sections T) where

end IsLieRinehartAlgebra

end StageAlgebra

end CategoryTheory
