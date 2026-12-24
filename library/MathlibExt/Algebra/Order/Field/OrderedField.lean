/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import MathlibExt.Order.StrictTotalOrder

/-!
# Ordered fields

An ordered field is a field with a strict total order `<` such that `x < y` implies
`x + z < y + z`, and such that the product of two elements greater than `0` is greater than `0`.
The order is part of the data of the structure, not a typeclass instance on the field.

## Main definitions

* `MathlibExt.OrderedField`: an ordered field structure on a field.
* `MathlibExt.OrderedField.ofLinearOrder`: the strict order of a linear order on a field that is
  compatible with addition and with multiplication by positive elements. Its relation is that
  strict order (`MathlibExt.OrderedField.ofLinearOrder_lt_iff`).

## Main results

* `MathlibExt.OrderedField.isStrictOrderedRing`: with the partial order in which `x ≤ y` means
  `x = y` or `x < y`, an ordered field is a strict ordered ring in Mathlib's sense.

## Implementation notes

The partial order of an ordered field `O` is `partialOrderOfSO O.lt`, in which `x ≤ y` means
`x = y` or `O.lt x y`; the least-upper-bound property of a strict total order uses the same partial
order. Mathlib's results on linearly ordered fields apply to `O` after
`letI := Classical.decRel O.lt; letI := linearOrderOfSTO O.lt` and
`haveI : IsStrictOrderedRing F := O.isStrictOrderedRing`.

## References

* [J. Lebl, *Basic Analysis I: Introduction to Real Analysis, Volume I* (§1.1, Definitions 1.1.1
  and 1.1.7, pp. 23–25)][lebl2026basic1]
-/

public section

namespace MathlibExt

open MathlibExt.Order

/-- **Ordered field.** Let $F$ be a field. An ordered field structure on $F$ is a binary relation
$<$ on $F$ that is irreflexive (no $x < x$), transitive ($x < y$ and $y < z$ imply $x < z$) and
total on distinct elements (if $x \ne y$, then $x < y$ or $y < x$), such that $x < y$ implies
$x + z < y + z$ for all $x, y, z \in F$, and such that $0 < x$ and $0 < y$ imply $0 < xy$ for all
$x, y \in F$.

Source: [J. Lebl, *Basic Analysis I: Introduction to Real Analysis, Volume I* (§1.1,
Definition 1.1.7, p. 25)][lebl2026basic1], for a field that is an ordered set in the sense of its
Definition 1.1.1 (p. 23): a relation $<$ that is transitive and satisfies trichotomy. -/
@[ext]
structure OrderedField (F : Type*) [Field F] extends StrictTotalOrder F where
  protected add_lt_add_left : ∀ {x y : F}, lt x y → ∀ z : F, lt (x + z) (y + z)
  protected mul_pos : ∀ {x y : F}, lt 0 x → lt 0 y → lt 0 (x * y)

namespace OrderedField

/-- **Ordered field of a compatible linear order.** Let $F$ be a field with a linear order $\le$,
with strict order $<$, such that $a < b$ implies $a + c < b + c$, and such that $0 < a$ and
$b < c$ imply $ab < ac$, for all $a, b, c \in F$. This is the ordered field structure on $F$ given
by the relation $<$.

Source: derived here. -/
def ofLinearOrder (F : Type*) [Field F] [LinearOrder F] [AddRightStrictMono F]
    [PosMulStrictMono F] : OrderedField F where
  lt := (· < ·)
  irrefl := lt_irrefl
  trans := lt_trans
  total := lt_or_gt_of_ne
  add_lt_add_left := add_lt_add_left
  mul_pos := mul_pos

-- The relation of `ofLinearOrder F` is the strict order `<` of the linear order of `F`.
@[simp]
theorem ofLinearOrder_lt_iff {F : Type*} [Field F] [LinearOrder F] [AddRightStrictMono F]
    [PosMulStrictMono F] (x y : F) : (ofLinearOrder F).lt x y ↔ x < y :=
  Iff.rfl

/-- **Ordered fields are strictly ordered rings.** Let $<$ be an ordered field structure on a field
$F$, that is, a relation on $F$ that is irreflexive, transitive and total on distinct elements, such
that, for all $x, y, z \in F$, $x < y$ implies $x + z < y + z$, and $0 < x$ and $0 < y$ imply
$0 < xy$. Let $x \le y$ mean that $x = y$ or $x < y$. Then, for all $a, b, c \in F$: $a \le b$
implies $a + c \le b + c$ and $c + a \le c + b$; $a + b \le a + c$ implies $b \le c$, and
$b + a \le c + a$ implies $b \le c$; and $0 < a$ and $b < c$ imply $ab < ac$ and $ba < ca$. Moreover
$0 \le 1$, and $F$ has two distinct elements.

Source: [J. Lebl, *Basic Analysis I: Introduction to Real Analysis, Volume I* (§1.1,
Proposition 1.1.8 (ii) and (vii) and the note after it, p. 26)][lebl2026basic1], for the clause
that $0 < a$ and $b < c$ imply $ab < ac$, for $a + c \le b + c$ and $c + a \le c + b$ when
$a \le b$, and for $0 \le 1$, which follows from the note's $1 > 0$; the other clauses are derived
here. -/
theorem isStrictOrderedRing {F : Type*} [Field F] (O : OrderedField F) :
    letI := partialOrderOfSO O.lt
    IsStrictOrderedRing F := by
  let := partialOrderOfSO O.lt
  have : IsOrderedAddMonoid F :=
    { add_le_add_left := fun a b hab c => by
        rcases hab with rfl | hab
        · exact le_rfl
        · exact Or.inr (O.add_lt_add_left hab c) }
  have : ZeroLEOneClass F := by
    refine ⟨Or.inr ?_⟩
    rcases O.total (zero_ne_one (α := F)) with h | h
    · exact h
    · have hneg : O.lt 0 (-1) := by simpa using O.add_lt_add_left h (-1)
      have hone : O.lt 0 1 := by simpa using O.mul_pos hneg hneg
      exact (O.irrefl 0 (O.trans hone h)).elim
  exact IsStrictOrderedRing.of_mul_pos fun _ _ => O.mul_pos

end OrderedField

end MathlibExt
