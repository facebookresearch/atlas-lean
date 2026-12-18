/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.KTheory.CStar.Projection.BlockSum

/-!
# The commutative monoid of finite projection classes

Finite matrix star projections modulo rectangular Murray--von Neumann
equivalence form a commutative monoid. Addition is induced by block sum; the
zero element is the class of the empty zero projection.

Functions on finite projections that respect the equivalence descend to the
quotient. Functions that also respect zero and block sum give additive maps
from the monoid. The coefficient ring may be nonunital or zero, and no
cancellation property is assumed.

## References

M. Rørdam, F. Larsen and N. Laustsen,
*An Introduction to K-Theory for C\*-Algebras*, Chapter 3.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CStarKTheory

noncomputable section

universe u v

namespace MatrixProjection

/-- **The setoid of rectangular Murray--von Neumann equivalence classes.** -/
def murrayVonNeumannSetoid
    (A : Type u) [NonUnitalRing A] [StarRing A] : Setoid (MatrixProjection A) where
  r := MurrayVonNeumannEquivalent
  iseqv := murrayVonNeumannEquivalent_equivalence A

end MatrixProjection

/-- **The commutative monoid of finite matrix projections modulo rectangular Murray--von Neumann
equivalence.** -/
abbrev ProjectionV (A : Type u) [NonUnitalRing A] [StarRing A] :=
  Quotient (MatrixProjection.murrayVonNeumannSetoid A)

namespace ProjectionV

variable {A : Type u} [NonUnitalRing A] [StarRing A]

/-- **The class of a finite matrix projection.** -/
def mk (p : MatrixProjection A) : ProjectionV A :=
  Quotient.mk _ p

/-- **Equality of projection classes is exactly rectangular Murray--von Neumann equivalence.** -/
@[simp]
theorem mk_eq_mk_iff (p q : MatrixProjection A) :
    mk p = mk q ↔ MatrixProjection.MurrayVonNeumannEquivalent p q := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound h

/-- **Every projection class has a finite matrix representative.** -/
theorem mk_surjective : Function.Surjective (mk : MatrixProjection A → ProjectionV A) := by
  intro x
  exact Quotient.inductionOn x fun p ↦ ⟨p, rfl⟩

/-- **Induction on a projection class through a finite matrix representative.** -/
@[elab_as_elim]
theorem inductionOn {motive : ProjectionV A → Prop}
    (x : ProjectionV A) (h : ∀ p, motive (mk p)) : motive x :=
  Quotient.inductionOn x h

/-- **Two-variable induction on projection classes.** -/
@[elab_as_elim]
theorem inductionOn₂ {motive : ProjectionV A → ProjectionV A → Prop}
    (x y : ProjectionV A) (h : ∀ p q, motive (mk p) (mk q)) : motive x y :=
  Quotient.inductionOn₂ x y h

/-- **Functions out of projection classes are equal when they agree on every finite matrix
representative.** -/
theorem function_ext {B : Type v} (f g : ProjectionV A → B)
    (h : ∀ p, f (mk p) = g (mk p)) : f = g := by
  funext x
  exact inductionOn x h

/-- **Addition of projection classes, induced by block sum.** -/
noncomputable def add (x y : ProjectionV A) : ProjectionV A :=
  Quotient.liftOn₂ x y
    (fun p q ↦ mk (MatrixProjection.blockSum p q))
    (by
      intro p q p' q' hp hq
      exact Quotient.sound
        (MatrixProjection.blockSum_murrayVonNeumannEquivalent hp hq))

/-- **Commutative monoid of projection classes.** Rectangular Murray--von Neumann classes add by
block sum, with the empty zero projection as zero. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (ProjectionV A) where
  add := add
  zero := mk (MatrixProjection.zero A 0)
  add_assoc x y z := by
    refine inductionOn x fun p ↦ ?_
    refine inductionOn y fun q ↦ ?_
    refine inductionOn z fun r ↦ ?_
    exact Quotient.sound (MatrixProjection.blockSum_assoc p q r)
  zero_add x := by
    refine inductionOn x fun p ↦ ?_
    exact Quotient.sound (MatrixProjection.zero_blockSum p)
  add_zero x := by
    refine inductionOn x fun p ↦ ?_
    exact Quotient.sound (MatrixProjection.blockSum_zero p)
  nsmul := fun n x ↦ n.rec (mk (MatrixProjection.zero A 0))
    (fun _ y ↦ add y x)
  nsmul_zero := by
    intro x
    rfl
  nsmul_succ := by
    intro n x
    rfl
  add_comm x y := by
    refine inductionOn₂ x y fun p q ↦ ?_
    exact Quotient.sound (MatrixProjection.blockSum_comm p q)

/-- **Addition of finite projection classes.** The sum of two canonical classes is the class of
their projection block sum. -/
@[simp]
theorem mk_add (p q : MatrixProjection A) :
    mk p + mk q = mk (MatrixProjection.blockSum p q) :=
  rfl

/-- **Zero projection class.** The zero element is the canonical class of the zero projection of
size zero. -/
theorem zero_eq_mk :
    (0 : ProjectionV A) = mk (MatrixProjection.zero A 0) :=
  rfl

/-- **Every zero matrix projection represents the monoid zero, independently of its finite
size.** -/
@[simp]
theorem mk_zero (n : ℕ) :
    mk (MatrixProjection.zero A n) = (0 : ProjectionV A) := by
  exact Quotient.sound
    (MatrixProjection.zero_murrayVonNeumannEquivalent_zero A n 0)

/-- **Lift a block-sum additive Murray--von Neumann invariant of finite matrix projections to an
additive homomorphism on stable projection classes.** -/
noncomputable def liftAddMonoidHom
    {G : Type v} [AddZero G]
    (f : MatrixProjection A → G)
    (hmvn : ∀ {p q},
      MatrixProjection.MurrayVonNeumannEquivalent p q → f p = f q)
    (hzero : f (MatrixProjection.zero A 0) = 0)
    (hadd : ∀ p q,
      f (MatrixProjection.blockSum p q) = f p + f q) :
    ProjectionV A →+ G where
  toFun := Quotient.lift f (fun _ _ h => hmvn h)
  map_zero' := by
    change f (MatrixProjection.zero A 0) = 0
    exact hzero
  map_add' x y := by
    refine inductionOn₂ x y fun p q => ?_
    change f (MatrixProjection.blockSum p q) = f p + f q
    exact hadd p q

/-- **The lifted homomorphism agrees with the original invariant on every finite projection
representative.** -/
@[simp]
theorem liftAddMonoidHom_mk
    {G : Type v} [AddZero G]
    (f : MatrixProjection A → G)
    (hmvn : ∀ {p q},
      MatrixProjection.MurrayVonNeumannEquivalent p q → f p = f q)
    (hzero : f (MatrixProjection.zero A 0) = 0)
    (hadd : ∀ p q,
      f (MatrixProjection.blockSum p q) = f p + f q)
    (p : MatrixProjection A) :
    liftAddMonoidHom f hmvn hzero hadd (mk p) = f p :=
  rfl

end ProjectionV

end

end CStarKTheory
