/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Data.Set.Defs

/-!
# Real and complex function algebras

A family of functions from a set to a type with an addition and a multiplication is a function
algebra when pointwise sums, products and scalar multiples of its members are again members.

## Main definitions

* `Set.IsFunctionAlgebra`: closure of a family of functions $X \to K$ under pointwise addition,
  pointwise multiplication and scalar multiplication by the elements of $K$.

## Implementation notes

The family need not contain $0$ or $1$, so the empty family is a function algebra. A nonempty
function algebra over a commutative semiring $K$ is the carrier of a `NonUnitalSubalgebra` of
`X → K`, and conversely; the empty family is the carrier of none.

## References

* [J. Lebl, *Basic Analysis II* (§11.7, Definition 11.7.5, p. 184)][lebl2026basic2]
-/

@[expose] public section

namespace Set

/-- **Real and complex function algebras.** Let $K$ be a type with an addition and a
multiplication, such as $\mathbb{R}$ or $\mathbb{C}$, and let $X$ be any set. A family $A$ of
functions $X \to K$ is a *function algebra* over $K$ when the pointwise sum $f + g$ and the
pointwise product $fg$ of any two members $f, g$ of $A$, and the pointwise multiple $cf$ of any
member $f$ by any $c \in K$, are members of $A$. The family need not contain the constant
function $1$, and it may be empty.

Source: introduced here, for functions with values in any type with an addition and a
multiplication, as the algebras of functions of [J. Lebl, *Basic Analysis II* (§11.7,
Definition 11.7.5, p. 184)][lebl2026basic2], which are defined there for real-valued and for
complex-valued functions. -/
def IsFunctionAlgebra {X K : Type*} [Add K] [Mul K] (A : Set (X → K)) : Prop :=
  (∀ f ∈ A, ∀ g ∈ A, f + g ∈ A) ∧ (∀ f ∈ A, ∀ g ∈ A, f * g ∈ A) ∧ ∀ c : K, ∀ f ∈ A, c • f ∈ A

end Set
