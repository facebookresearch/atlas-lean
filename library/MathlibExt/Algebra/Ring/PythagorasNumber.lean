/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Data.ENat.Lattice

/-!
# The Pythagoras number of a ring

The Pythagoras number of a commutative ring `A` is the least positive integer `n` such that every
finite sum of squares in `A` is a sum of `n` squares, and `⊤` when there is no such `n`.

## Main definitions

* `MathlibExt.Algebra.Ring.PythagorasNumber.pythagorasNumber`: the Pythagoras number, in `ℕ∞`.

## Implementation notes

The finite sums of squares are Mathlib's `IsSumSq`. The value is the infimum in `ℕ∞` of the
positive integers `n` such that every `a` with `IsSumSq a` equals `∑ i : Fin n, b i ^ 2` for some
`b : Fin n → A`. The infimum of the empty set is `⊤`, which stands for the value `∞` when no such
uniform bound exists. The entries `b i` may be zero, so the representations allow zero summands.
The definition is made for every commutative ring, without assuming that `2` is invertible.

## References

* [Y. Hu, *The Pythagoras number and the u-invariant of Laurent series fields in several
  variables* (arXiv:1303.1005v2, (2.1)–(2.2), pp. 3–4) (not read; unverified)][hu2015pythagoras]
* [O. Benoist, *Sums of squares in function fields over Henselian local fields*
  (arXiv:1905.11665v2, introduction, p. 1) (not read; unverified)][benoist2020sums]
-/

@[expose] public section

namespace MathlibExt.Algebra.Ring.PythagorasNumber

/-- **Pythagoras number of a field or ring.** Let $A$ be a commutative ring with identity in which
$2$ is invertible. Its Pythagoras number $p(A)$ is the least positive integer $n$ such that every
finite sum of squares in $A$ can be written $b_1^2 + \cdots + b_n^2$ with $b_i \in A$. If no such
uniform bound exists, set $p(A) = \infty$. Zero summands are allowed. For a field $F$ of
characteristic different from two, the term *pythagorean* means $p(F) = 1$.

The definition is made for every commutative ring with identity, without assuming that $2$ is
invertible. The value $\infty$ is the top element of the extended natural numbers.

Source: [Y. Hu, *The Pythagoras number and the u-invariant of Laurent series fields in several
variables* (arXiv:1303.1005v2, (2.1)–(2.2), pp. 3–4) (not read; unverified)][hu2015pythagoras];
[O. Benoist, *Sums of squares in function fields over Henselian local fields*
(arXiv:1905.11665v2, introduction, p. 1) (not read; unverified)][benoist2020sums]. -/
noncomputable def pythagorasNumber (A : Type*) [CommRing A] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 0 < n) (_ : ∀ a : A, IsSumSq a → ∃ b : Fin n → A, a = ∑ i, b i ^ 2), (n : ℕ∞)

end MathlibExt.Algebra.Ring.PythagorasNumber
