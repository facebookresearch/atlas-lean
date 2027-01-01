/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Logic.ActionLogic
public import Mathlib.Order.Heyting.Basic

/-!
# GBI-algebras

A GBI-algebra is a Heyting algebra that also carries a monoid structure whose multiplication has a
left and a right division for the lattice order.

## Implementation notes

* `GBIAlgebra A` extends Mathlib's `HeytingAlgebra A` and `Monoid A` and main's
  `MathlibExt.ActionLogic.Residuation A`: the fields `under` and `over` of the latter are the left
  division $x \backslash z$ (`under x z`) and the right division $z / y$ (`over z y`), with the laws
  `under_iff` and `over_iff`.
* Mathlib's `HeytingAlgebra` also has a complement `xᶜ`, which its laws fix as `x ⇨ ⊥`
  (`himp_bot`), so it adds no choice to a Heyting algebra $(A, \wedge, \vee, \to, \top, \bot)$.

## References

* [N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, *The logic of bunched implications is
  undecidable*][galatos2026bi] (not read; unverified)
-/

@[expose] public section

namespace MathlibExt

/-- **GBI-algebras.** A GBI-algebra (generalized bunched implication algebra) is an algebra
$(A, \wedge, \vee, \to, \top, \bot, \cdot, \backslash, /, 1)$ such that
$(A, \wedge, \vee, \to, \top, \bot)$ is a Heyting algebra, with lattice order $\le$, greatest
element $\top$ and least element $\bot$; $(A, \cdot, 1)$ is a monoid, that is, $\cdot$ is
associative and $1 \cdot x = x = x \cdot 1$ for every $x \in A$, and $\cdot$ need not be
commutative; and $\backslash$ and $/$ are the left and the right division of $\cdot$: for all
$x, y, z \in A$,

$$x \cdot y \le z \iff y \le x \backslash z \iff x \le z / y.$$

Source: [N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, *The logic of bunched
implications is undecidable* (Section 1 (p. 46:2) and Section 2, Definition 4
(p. 46:4))][galatos2026bi] (not read; unverified). -/
class GBIAlgebra (A : Type*) extends HeytingAlgebra A, Monoid A, ActionLogic.Residuation A

end MathlibExt
