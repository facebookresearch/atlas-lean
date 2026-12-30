/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Binomial
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Numerical polynomials with values in an abelian group

A function from the integers to an abelian group is a numerical polynomial when, from some integer
on, it is a sum of binomial coefficients of its argument times fixed elements of the group. This
file defines the notion.

## Main definitions

* `IsNumericalPolynomial f`: from some integer on, `f : ℤ → B` agrees with
  `n ↦ ∑ i ≤ r, Ring.choose n i • b i` for some `r` and some `b`.

## Implementation notes

The source's functions need only be defined for large enough integers. Here they are functions on
all of `ℤ`, and the definition looks only at their values from some integer on. The binomial
coefficient of an integer is `Ring.choose`, and an integer times an element of `B` is the integer
action of the additive group.

## References

* [The Stacks project authors, *The Stacks Project* (Tag 00JX, Definition 10.58.3)][stacks-project]:
  the definition.
-/

@[expose] public section

namespace MathlibExt.RingTheory.NumericalPolynomial

open scoped BigOperators

/-- **Numerical polynomial with values in an abelian group.** Fix an abelian group $B$, written
additively. We call a function $f$ from the integers to $B$ a numerical polynomial when some
nonnegative integer $r$, elements $b_0, \ldots, b_r$ of $B$ and an integer $N$ satisfy

$$f(n) = \sum_{i=0}^{r} \binom{n}{i} b_i \quad \text{for every integer } n \ge N,$$

where $\binom{n}{i} = n(n-1)\cdots(n-i+1)/i!$ is the binomial coefficient of the integer $n$ and an
integer times an element of $B$ is taken in the additive group $B$. Only the values of $f$ from
some integer on matter, so a function defined only for large enough integers is covered by
extending it arbitrarily.

Source: [The Stacks project authors, *The Stacks Project* (Tag 00JX, Definition
10.58.3)][stacks-project]. -/
def IsNumericalPolynomial {B : Type*} [AddCommGroup B] (f : ℤ → B) : Prop :=
  ∃ (r : ℕ) (b : Fin (r + 1) → B) (N : ℤ), ∀ n ≥ N, f n = ∑ i : Fin (r + 1), Ring.choose n i • b i

end MathlibExt.RingTheory.NumericalPolynomial
