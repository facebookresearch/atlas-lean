/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Completely integrally closed domains

A commutative integral domain $R$ with fraction field $K$ is completely integrally closed (also
called completely normal) if every element $x$ of $K$ that is almost integral over $R$ lies in $R$,
with $R$ identified with its image in $K$: whenever a single nonzero $d \in R$ satisfies
$d x^n \in R$ for every $n \ge 0$, the element $x$ lies in $R$.

## Main definitions

* `MathlibExt.RingTheory.IsCompletelyIntegrallyClosed`: the domain $R$ is completely integrally
  closed.

## Implementation notes

The fraction field is Mathlib's `FractionRing R`, and $R$ is identified with its image under
`algebraMap R (FractionRing R)`, which is injective because $R$ is a domain; "$x \in R$" is
membership in the range of that map. "Almost integral" is Mathlib's `IsAlmostIntegral R x`: some
non-zero-divisor $r$ of $R$ has $r \cdot x^n$ in the image of $R$ for every natural number $n$,
including $n = 0$. In a domain the non-zero-divisors are exactly the nonzero elements, so this is
the condition above. Equivalently, the complete integral closure of $R$ in its fraction field,
Mathlib's `completeIntegralClosure R (FractionRing R)`, is the bottom subalgebra, the image of $R$;
the test file checks this. The definition takes the hypothesis that $R$ is an integral domain, the
setting of the notion, although its condition does not use it.

## References

* [R. Gilmer, *On complete integral closure and Archimedean valuation domains*
  (pp. 377–378)][gilmer1996complete] (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.RingTheory

/-- A commutative integral domain $R$ with fraction field $K$ is **completely integrally closed**
(also called **completely normal**) if every element $x \in K$ that is almost integral over $R$ lies
in $R$, with $R$ identified with its image in $K$. Here $x$ is almost integral over $R$ when a
single nonzero $d \in R$ satisfies $d x^n \in R$ for every $n \ge 0$. Thus the definition says that
if some nonzero $d \in R$ has $d x^n \in R$ for all $n \ge 0$, then $x \in R$. The notion is stated
for integral domains; its condition does not itself use that $R$ is a domain.

Source: [R. Gilmer, *On complete integral closure and Archimedean valuation domains*
(pp. 377–378)][gilmer1996complete] (not read; unverified). -/
def IsCompletelyIntegrallyClosed (R : Type*) [CommRing R] [_hR : IsDomain R] : Prop :=
  ∀ x : FractionRing R, IsAlmostIntegral R x → x ∈ (algebraMap R (FractionRing R)).range

end MathlibExt.RingTheory
