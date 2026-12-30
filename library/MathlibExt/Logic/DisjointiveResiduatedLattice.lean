/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Lattice

/-!
# Disjointive distributive residuated lattices

A disjointive distributive residuated lattice is a bounded distributive lattice with an associative
multiplication that two divisions residuate on both sides, and with a unary operation $\neg$ such
that $x \wedge \neg x = \bot$ for every $x$.

## Implementation notes

* `DisjointiveDistribResiduatedLattice A` extends Mathlib's `DistribLattice A`, `BoundedOrder A`
  and `Semigroup A`. The order `≤` of `DistribLattice` is the lattice order, with `x ≤ y` exactly
  when `x ⊓ y = x` (Mathlib's `inf_eq_left`); `Semigroup` gives an associative `*` without a unit.
* The left division $x \backslash z$ is the field `leftDiv x z`, the right division $z / y$ is the
  field `rightDiv z y`, and $\neg$ is the field `neg`. The symbols `\` and `/` are not used as
  notation because Mathlib already uses them for `SDiff` and `Div`.
* Main's `MathlibExt.ActionLogic.Residuation` is not reused: it is stated over a `Monoid`, so it
  requires a unit element, while the multiplication here need not have one.

## References

* [N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, *The logic of bunched implications is
  undecidable*][galatos2026bi] (not read; unverified)
-/

@[expose] public section

namespace MathlibExt

/-- **Disjointive distributive residuated lattices.** A disjointive distributive residuated lattice
is an algebra $(A, \wedge, \vee, \top, \bot, \neg, \cdot, \backslash, /)$ such that
$(A, \wedge, \vee, \top, \bot)$ is a bounded distributive lattice, whose lattice order $\le$ has
$x \le y$ exactly when $x \wedge y = x$, with greatest element $\top$ and least element $\bot$;
the multiplication $\cdot$ is associative, and no unit element is required; the two divisions
$\backslash$ and $/$ residuate $\cdot$, that is, for all $x, y, z \in A$,

$$x \cdot y \le z \iff y \le x \backslash z \iff x \le z / y;$$

and $\neg$ is disjointive: $x \wedge \neg x = \bot$ for every $x \in A$.

Source: [N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, *The logic of bunched
implications is undecidable* (Section 2, Definition 4 (p. 46:4) and Definition 5 with the
paragraph before it (pp. 46:4–46:5))][galatos2026bi] (not read; unverified). -/
class DisjointiveDistribResiduatedLattice (A : Type*) extends DistribLattice A, BoundedOrder A,
    Semigroup A where
  /-- The left division, sending $x$ and $z$ to $x \backslash z$. -/
  leftDiv : A → A → A
  /-- The right division, sending $z$ and $y$ to $z / y$. -/
  rightDiv : A → A → A
  /-- The disjointive operation $\neg$. -/
  neg : A → A
  /-- For all $x, y, z$: $x \cdot y \le z$ if and only if $y \le x \backslash z$. -/
  mul_le_iff_le_leftDiv (x y z : A) : x * y ≤ z ↔ y ≤ leftDiv x z
  /-- For all $x, y, z$: $x \cdot y \le z$ if and only if $x \le z / y$. -/
  mul_le_iff_le_rightDiv (x y z : A) : x * y ≤ z ↔ x ≤ rightDiv z y
  /-- For every $x$: $x \wedge \neg x = \bot$. -/
  inf_neg_self (x : A) : x ⊓ neg x = ⊥

end MathlibExt
