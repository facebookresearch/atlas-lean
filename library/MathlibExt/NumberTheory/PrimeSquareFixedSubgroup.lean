/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# A fixed subgroup modulo a prime square

Translation in the acting group multiplies the middle module by a principal unit. Reduction
kills its fixed subgroup, although the action on the quotient is trivial.
-/

namespace MetaMathlibExt

variable (p : ℕ) [Fact p.Prime]

/-- Multiplication by $p$ on lifts from residues modulo $p$ to residues modulo $p^2$. -/
public def primeSquareInclusion : ZMod p →+ ZMod (p * p) where
  toFun a := ((p * a.val : ℕ) : ZMod (p * p))
  map_zero' := by simp
  map_add' a b := by
    simp only [← Nat.cast_add, ← Nat.mul_add]; apply (ZMod.natCast_eq_natCast_iff ..).2
    apply Nat.ModEq.mul_left'; simp [Nat.ModEq, ZMod.val_add]

/-- Reduction modulo $p$. -/
public def primeSquareReduction : ZMod (p * p) →+* ZMod p := ZMod.castHom (dvd_mul_right p p) _

private theorem lift_reduce (a : ZMod (p * p)) :
    primeSquareInclusion p (primeSquareReduction p a) = p * a := by
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective a
  rw [map_natCast]; change ((p * (n : ZMod p).val : ℕ) : ZMod (p * p)) = _
  rw [← Nat.cast_mul]; apply (ZMod.natCast_eq_natCast_iff ..).2
  apply Nat.ModEq.mul_left'; simp [Nat.ModEq, ZMod.val_natCast]

private theorem reduce_lift (a : ZMod p) :
    primeSquareReduction p (primeSquareInclusion p a) = 0 := by
  change primeSquareReduction p ((p * a.val : ℕ) : ZMod (p * p)) = 0
  simp

private theorem lift_injective : Function.Injective (primeSquareInclusion p) := by
  intro a b h
  have e := (ZMod.natCast_eq_natCast_iff (p * a.val) (p * b.val) (p * p)).mp h
  have ab := (ZMod.natCast_eq_natCast_iff a.val b.val p).2
    (e.mul_left_cancel' (Fact.out : p.Prime).ne_zero)
  simpa only [ZMod.natCast_zmod_val] using ab

private theorem square_zero (a b : ZMod p) :
    primeSquareInclusion p a * primeSquareInclusion p b = 0 := by
  change ((p * a.val : ℕ) : ZMod (p * p)) * ((p * b.val : ℕ) : ZMod (p * p)) = 0
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]; exact ⟨a.val * b.val,by ring⟩

/-- The cyclic group acts by additive automorphisms via multiplication by $1+pg$. -/
public def primeSquareAction : ZMod p →+ AddAut (ZMod (p * p)) := by
  let I := primeSquareInclusion p
  let act (g : ZMod p) (x : ZMod (p * p)) := (1 + I g) * x
  have comp (g h : ZMod p) (x) : act g (act h x) = act (g + h) x := by
    dsimp [act]; rw [map_add]; linear_combination x * square_zero p g h
  have zero (x) : act 0 x = x := by simp [act]
  exact {
    toFun := fun g ↦ {
      toFun := act g, invFun := act (-g)
      left_inv := fun x ↦ by rw [comp,neg_add_cancel,zero]
      right_inv := fun x ↦ by rw [comp,add_neg_cancel,zero]
      map_add' := fun x y ↦ mul_add _ x y }
    map_zero' := AddEquiv.ext (fun x ↦ zero x)
    map_add' := fun a b ↦ AddEquiv.ext (fun x ↦ (comp a b x).symm) }

/-- **Invariants need not surject in a short exact sequence modulo a prime square.**
For a prime $p$ and $G=\mathbb Z/p\mathbb Z$ acting on $\mathbb Z/p^2\mathbb Z$ by $a\cdot
g=a(1+pg)$ and trivially on $\mathbb Z/p\mathbb Z$, consider $0\to\mathbb Z/p\to\mathbb
Z/p^2\to\mathbb Z/p\to0$. The inclusion is multiplication by $p$ on lifts, the projection is
reduction, and the end groups have trivial action. The entire fixed subgroup of the middle term is
its kernel, so the induced map on invariants is zero with nonzero target.

Source: Kiran S. Kedlaya, *Notes on class field theory*, Example 3.1.4, printed p. 28,
<https://kskedlaya.org/papers/cft-ptx.pdf#page=32>, assigned in UCSD Math 204B (Winter 2021). -/
public theorem prime_square_fixed_subgroup_exact_sequence :
    Function.Injective (primeSquareInclusion p) ∧ Function.Surjective (primeSquareReduction p) ∧
    (∀ x, primeSquareReduction p x = 0 ↔ ∃ a, primeSquareInclusion p a = x) ∧
    (∀ g a, primeSquareAction p g (primeSquareInclusion p a) = primeSquareInclusion p a) ∧
    (∀ g x, primeSquareReduction p (primeSquareAction p g x) = primeSquareReduction p x) ∧
    (∀ x, (∀ g, primeSquareAction p g x = x) ↔ primeSquareReduction p x = 0) ∧
    ¬ Function.Surjective (fun x : {x // ∀ g, primeSquareAction p g x = x} ↦
      primeSquareReduction p x.val) := by
  have act (g : ZMod p) (x : ZMod (p * p)) :
      primeSquareAction p g x = (1 + primeSquareInclusion p g) * x := rfl
  have exactness (x) : primeSquareReduction p x = 0 ↔ ∃ a, primeSquareInclusion p a = x := by
    constructor
    · obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective x
      rw [map_natCast, ZMod.natCast_eq_zero_iff]; rintro ⟨k,rfl⟩
      refine ⟨(k : ℕ),?_⟩; simpa only [map_natCast,Nat.cast_mul] using
        lift_reduce p (k : ZMod (p * p))
    · rintro ⟨a,rfl⟩; exact reduce_lift p a
  have fixes (g : ZMod p) (a : ZMod p) :
      primeSquareAction p g (primeSquareInclusion p a) = primeSquareInclusion p a := by
    rw [act,add_mul,one_mul,square_zero,add_zero]
  have fixed (x) : (∀ g, primeSquareAction p g x = x) ↔ primeSquareReduction p x = 0 := by
    constructor
    · intro H; have h := H 1; rw [act] at h
      have one : primeSquareInclusion p 1 = p := by simpa using lift_reduce p 1
      change (1 + primeSquareInclusion p 1) * x = x at h; rw [one,add_mul,one_mul] at h
      apply lift_injective p; rw [lift_reduce,map_zero]; linear_combination h
    · intro e; obtain ⟨a,rfl⟩ := (exactness x).mp e; exact fun g ↦ fixes g a
  refine ⟨lift_injective p,?_,exactness,fixes,?_,fixed,?_⟩
  · intro a; obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective a; exact ⟨n,map_natCast _ _⟩
  · intro g x; simp only [act,map_mul,map_add,map_one,reduce_lift,add_zero,one_mul]
  · intro H; obtain ⟨x,h⟩ := H 1; exact one_ne_zero (h.symm.trans ((fixed x).mp x.2))

end MetaMathlibExt
