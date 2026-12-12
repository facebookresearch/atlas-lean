# A product of nontrivial semirings with at least two indices is not local

Let $I$ be a set with at least two distinct elements, and for every $i\in I$ let $R_i$ be a semiring with identity and $0\ne 1$. Then the product semiring $\prod_{i\in I}R_i$, with its coordinatewise operations, is not local. No finiteness of $I$, commutativity of multiplication, or additive inverses are assumed.

Here a semiring is local if it is nontrivial and, whenever $a+b=1$, at least one of $a$ and $b$ is a unit. A unit has a two-sided multiplicative inverse.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Example (3.7), p. 11, for the product of **two nonzero commutative rings**. The general indexed semiring assertion is the pinned theorem below.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsLocalRing.not_isLocalRing_of_nontrivial_pi](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/NonLocalRing.lean#L43 "IsLocalRing.not_isLocalRing_of_nontrivial_pi").
