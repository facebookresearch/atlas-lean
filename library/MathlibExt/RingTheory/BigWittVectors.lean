/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.Divisors

/-!
# Big Witt vectors and their ghost components

A truncation set is a set of positive integers that contains every positive divisor of each of
its elements. For a truncation set `S` and a commutative ring `A`, the big Witt vectors of `A`
for `S` are the families `(a_n)_{n ∈ S}` of elements of `A`, so that their set `W_S(A)` is
`A^S`; the `n`-th ghost component of such a family is `w_n(a) = ∑_{e ∣ n} e a_e^{n/e}`, and a
ring homomorphism acts on big Witt vectors coordinate by coordinate. This module defines these
objects. It does not define the big Witt ring structure on `W_S(A)`.

## Main definitions

* `IsTruncationSet`: truncation sets of positive integers.
* `BigWittVector`: the big Witt vectors `W_S(A) = A^S`, as a set.
* `ghostComponent`, `ghostMap`: the ghost components and the ghost map `W_S(A) → A^S`.
* `BigWittVector.map`: the action of a ring homomorphism, coordinate by coordinate.

## Implementation notes

* Mathlib's `WittVector p R` are the `p`-typical Witt vectors, indexed by `ℕ`; the big Witt
  vectors here are indexed by a truncation set of positive integers (`ℕ+`), as in the source.
* The ghost components take the truncation set property as an argument: it makes every divisor
  `e` of an element `n` of `S` an element of `S`, so that the coordinate `a_e` exists.
* `BigWittVector S A` is a `def`, so that instance search does not give it the coordinatewise
  ring structure of `S → A`; a later big Witt ring structure can then be an instance on it.

## References

* [L. Hesselholt, *The big de Rham–Witt complex*][hesselholt2015big]
-/

@[expose] public section

namespace MathlibExt.RingTheory.BigWittVectors

/-- **Truncation sets.** A truncation set is a set `S` of positive integers that contains every
positive divisor of each of its elements; the empty set is one.

Source: [L. Hesselholt, *The big de Rham–Witt complex* (read as arXiv:1006.3125v3, §1,
pp. 5–6)][hesselholt2015big]. -/
def IsTruncationSet (S : Set ℕ+) : Prop :=
  ∀ n ∈ S, ∀ e : ℕ+, e ∣ n → e ∈ S

/-- **Big Witt vectors.** The big Witt vectors of `A` for a set `S` of positive integers are the
families `(a_n)_{n ∈ S}` of elements of `A`: as a set, `W_S(A)` is `A^S`. The big Witt ring
structure on this set is not defined here. The type is a `def`, not an `abbrev`, so it does not
inherit the coordinatewise ring structure of `S → A`, which is the structure of the target of the
ghost map and not the big Witt ring structure.

Source: [L. Hesselholt, *The big de Rham–Witt complex* (read as arXiv:1006.3125v3, §1,
pp. 5–6)][hesselholt2015big]. -/
def BigWittVector (S : Set ℕ+) (A : Type*) : Type _ :=
  S → A

variable {S : Set ℕ+} {A B : Type*} [CommRing A] [CommRing B]

/-- **Ghost components.** For a truncation set `S`, the `n`-th ghost component of a big Witt
vector `a` is `w_n(a) = ∑_{e ∣ n} e a_e^{n/e}`, the sum running over the positive divisors `e`
of `n`.

Source: [L. Hesselholt, *The big de Rham–Witt complex* (read as arXiv:1006.3125v3, §1,
pp. 5–6)][hesselholt2015big]. -/
def ghostComponent (hS : IsTruncationSet S) (a : BigWittVector S A) (n : S) : A :=
  ∑ e ∈ ((n : ℕ+) : ℕ).divisors.attach,
    ((e : ℕ) : A) * a ⟨⟨e, Nat.pos_of_mem_divisors e.2⟩,
      hS n n.2 _ (PNat.dvd_iff.mpr (Nat.mem_divisors.mp e.2).1)⟩ ^ (((n : ℕ+) : ℕ) / e)

/-- **The ghost map.** For a truncation set `S`, the ghost map sends a big Witt vector `a` to the
family `(w_n(a))_{n ∈ S}` of its ghost components, an element of `A^S`.

Source: [L. Hesselholt, *The big de Rham–Witt complex* (read as arXiv:1006.3125v3, §1,
pp. 5–6)][hesselholt2015big]. -/
def ghostMap (hS : IsTruncationSet S) (a : BigWittVector S A) : S → A :=
  fun n => ghostComponent hS a n

/-- **Action of ring homomorphisms.** Each ring homomorphism `f` from `A` to `B` acts on big
Witt vectors coordinate by coordinate: `(a_n)_{n ∈ S} ↦ (f a_n)_{n ∈ S}`.

Source: [L. Hesselholt, *The big de Rham–Witt complex* (read as arXiv:1006.3125v3, §1,
pp. 5–6)][hesselholt2015big]. -/
def BigWittVector.map (f : A →+* B) (a : BigWittVector S A) : BigWittVector S B :=
  fun n => f (a n)

end MathlibExt.RingTheory.BigWittVectors
