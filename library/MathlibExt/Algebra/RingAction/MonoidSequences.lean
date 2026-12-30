/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.GroupTheory.GroupAction.Hom

/-!
# Rings of monoid-indexed sequences

The values may lie in any semiring `R`. On the pointwise semiring `M → R`, the shift by `m` reads
the coordinate `l * m`.
Right multiplication on indices gives a *left* action on sequences: shifting by `b` and
then by `a` reads `(l * a) * b`. No commutativity of the indices is needed.

For `ℕ` and `ℤ` (written multiplicatively via `Multiplicative`), adding one gives the ordinary
one-sided and two-sided shifts. On `ℕ × ℕ` and `ℤ × ℤ`, the two unit vectors shift a grid east
and north. On the free monoid over a finite alphabet, a shift appends a word on the right.
`liftEquiv` characterizes equivariant maps into each of these rings by evaluation at the identity.

See G. Pogudin, T. Scanlon and M. Wibmer, *Solving difference equations in sequences:
universality and undecidability*, §2, Examples 2.2 and 2.7–2.9
(https://arxiv.org/pdf/1909.03239v2). There the values lie in a commutative ring, a special case
of the semirings allowed here.
-/

@[expose] public section

namespace MonoidSequences

variable (M R : Type*) [Monoid M] [Semiring R]

/-- The semiring of `M`-sequences with values in a semiring `R` is the pointwise semiring
`M → R`, equipped with this action by semiring endomorphisms. The shift by `m` precomposes with
right multiplication by `m`. The action is explicit, so it does not replace the usual pointwise
actions on functions. For a commutative ring `R` this is the ring of `M`-sequences of Pogudin,
Scanlon and Wibmer, a special case. -/
def rightShiftAction : M →* ((M → R) →+* (M → R)) where
  toFun m := RingHom.pi fun l => Pi.evalRingHom (fun _ : M => R) (l * m)
  map_one' := RingHom.ext fun x => funext fun l => congrArg x (mul_one l)
  map_mul' a b := RingHom.ext fun x => funext fun l => congrArg x (mul_assoc l a b).symm

@[simp] theorem rightShiftAction_apply (m : M) (x : M → R) (l : M) :
    rightShiftAction M R m x l = x (l * m) := rfl

/-- Constant sequences are fixed by every shift. -/
@[simp] theorem rightShiftAction_const (m : M) (r : R) :
    rightShiftAction M R m (Pi.constRingHom M R r) = Pi.constRingHom M R r := rfl

/-- For an additive index (in particular `ℕ`, `ℤ`, or either two-dimensional grid), shifting
by `j` reads the coordinate `i + j`, not the product in a multiplicative structure on the index. -/
theorem rightShiftAction_ofAdd {I : Type*} [AddMonoid I] (j : I)
    (x : Multiplicative I → R) (i : I) :
    rightShiftAction (Multiplicative I) R (Multiplicative.ofAdd j) x (Multiplicative.ofAdd i) =
      x (Multiplicative.ofAdd (i + j)) := rfl

/-- On words, a shift appends its argument on the right. This works for any alphabet,
in particular for every finite alphabet. -/
theorem rightShiftAction_ofList {α : Type*} (w : List α) (x : FreeMonoid α → R) (u : List α) :
    rightShiftAction (FreeMonoid α) R (.ofList w) x (.ofList u) = x (.ofList (u ++ w)) := rfl

section Equivariant

variable (A : Type*) [Semiring A] [MulSemiringAction M A]

/-- Ring maps from a semiring `A` with an action of `M` by semiring endomorphisms to a semiring
`R` correspond to equivariant ring maps into the sequence semiring. The forward map records each
orbit; its inverse evaluates at the identity index. The target uses the tautological action of
ring endomorphisms along `rightShiftAction M R`. Commutative `M`-rings `A` and commutative rings
`R` are a special case. -/
def liftEquiv : (A →+* R) ≃ (A →ₑ+*[rightShiftAction M R] (M → R)) where
  toFun f :=
    { RingHom.pi (fun m => f.comp (MulSemiringAction.toRingHom M A m)) with
      map_smul' := fun m a => funext fun l => congrArg f (mul_smul l m a).symm }
  invFun g := (Pi.evalRingHom (fun _ : M => R) 1).comp g.toRingHom
  left_inv f := RingHom.ext fun a => congrArg f (one_smul M a)
  right_inv g := by
    apply MulSemiringActionHom.ext
    intro a
    funext m
    calc
      g (m • a) 1 = rightShiftAction M R m (g a) 1 := congrFun (g.map_smulₛₗ m a) 1
      _ = g a m := congrArg (g a) (one_mul m)

@[simp] theorem liftEquiv_apply (f : A →+* R) (a : A) (m : M) :
    liftEquiv M R A f a m = f (m • a) := rfl

@[simp] theorem liftEquiv_symm_apply (g : A →ₑ+*[rightShiftAction M R] (M → R)) (a : A) :
    (liftEquiv M R A).symm g a = g a 1 := rfl

/-- Equivariant ring maps into sequences are determined by their values at the identity index. -/
theorem equivariant_ext {g h : A →ₑ+*[rightShiftAction M R] (M → R)}
    (h₁ : ∀ a, g a 1 = h a 1) : g = h :=
  (liftEquiv M R A).symm.injective (RingHom.ext h₁)

end Equivariant

end MonoidSequences
