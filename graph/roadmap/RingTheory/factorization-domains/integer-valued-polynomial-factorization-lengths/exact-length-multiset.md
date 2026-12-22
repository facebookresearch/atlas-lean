# Realizing a multiset of factorization lengths in integer-valued polynomials

Write $\operatorname{Int}(\mathbb Z)=\{g\in\mathbb Q[X]:g(a)\in\mathbb Z\text{ for every }a\in\mathbb Z\}$. In this ring a factorization of $H$ expresses $H$ as a product of irreducibles. Its length counts the factors, including repetitions. Two such products represent the same factorization class if one can reorder the factors of one product and match each to a unit multiple of the corresponding factor of the other.

Let $n\ge1$ and let $1\le m_1\le\cdots\le m_n$ be integers. One can construct $H\in\operatorname{Int}(\mathbb Z)$ with exactly $n$ factorization classes in this ring. They can be indexed from $1$ to $n$ so that class $i$ has length $m_i+1$. Equal entries of the list thus specify different classes of the same length; there are no further classes.

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) gives the ambient ring $\mathbb Q[X]$, and [Subring containing the identity](../../../Algebra/rings-and-fields/subring-with-identity.md) describes the ring structure on the polynomials that take integer values on $\mathbb Z$.
- [Irreducible elements in a monoid](../../../Algebra/divisibility-and-gcd/irreducible-elements.md) gives the factor condition in the multiplicative monoid of $\operatorname{Int}(\mathbb Z)$; Frisch counts nonzero nonunits and uses association in that same ring, not in $\mathbb Q[X]$.
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md) gives the units of $\operatorname{Int}(\mathbb Z)$ by which matched factors may differ.
- [Integer-valued rational polynomials in a set of variables](../../ideals-and-constructions/witt-vectors-delta-rings-and-prisms/witt-vectors/binomial-rings-and-integer-valued-polynomials/integer-valued-polynomials-on-integer-tuples.md) defines $\operatorname{Int}(\mathbb Z^S)$; $\operatorname{Int}(\mathbb Z)$ is its case of one variable.

## Proof depends on

- For an integer polynomial $g$, its fixed divisor is the nonnegative gcd of the values $g(a)$ for $a\in\mathbb Z$; Lemma 4 describes factorizations of a product of primitive irreducibles divided by a prime $p$ when the fixed divisor of the product is $p$.
- Lemma 5 uses the [Chinese remainder theorem as an algebra isomorphism](../../ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md) for coprime prime ideals $(q)$ of $\mathbb Z$ to choose representatives modulo $p$ that miss a residue class at every other prime.
- Lemma 6 uses coefficient congruences and [Eisenstein's criterion](../factorization-in-polynomial-rings/eisenstein-criterion.md) to replace monic integer polynomials by pairwise nonassociated irreducibles of the same degrees while preserving the fixed divisors of all subproducts.
- In the proof of Theorem 9 the blocks of residue classes encode the prescribed integers $m_i$; the minimal selections in Lemma 4 correspond to omitting one entire block of the indexed factors.

## Expansion

Formalize the existence of a polynomial with the exact multiplicities of lengths prescribed in Frisch's Theorem 9.

## Related

- [Strong atoms of integer-valued polynomials with square-free denominator](https://github.com/facebookresearch/atlas-lean/blob/e5c549b1e4bde799f3d35c1590c5f65665917bb3/graph/roadmap/Algebra/polynomials/denominators-of-rational-polynomials/strong-atoms-with-square-free-denominator.md): Frisch–Nakato characterize when powers of a given atom have only the expected factorization, rather than constructing an element with prescribed factorizations.

## Sources

- Sophie Frisch, [*A construction of integer-valued polynomials with prescribed sets of lengths of factorizations*](https://doi.org/10.1007/s00605-013-0508-z), *Monatshefte für Mathematik* **171** (2013), nos. 3–4, 341–350. Locators for [arXiv:1112.5753v3](https://arxiv.org/abs/1112.5753v3): notation and conventions, pp. 1–2; fixed divisor, p. 2; Lemmas 4–6, pp. 5–6; Theorem 9, p. 7 and proof, pp. 8–9.
- Mathlib, [Associated](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Associated.lean#L30 "Associated") and [Eisenstein's criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Eisenstein/Criterion.lean#L174 "Polynomial.irreducible_of_eisenstein_criterion"), for association and the polynomial irreducibility test.
