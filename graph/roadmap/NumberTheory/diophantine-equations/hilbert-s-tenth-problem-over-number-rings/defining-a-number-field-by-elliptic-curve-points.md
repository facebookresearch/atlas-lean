# Defining a number field by elliptic curve points

Let $G$ be a number field, let $L/G$ be an infinite algebraic extension and let $q$ be a rational prime. Suppose a finite place $v$ of $G$ is completely $q$-bounded in $L$: there is a number field $G\subseteq M\subset L$ such that for every number field $M\subseteq F\subset L$, every place $t$ of $M$ over $v$ and every place $w$ of $F$ over $t$, the degree $[F_w:M_t]$ of the completions is prime to $q$.

Suppose an elliptic curve $E$ over $G$ satisfies $E(L)=E(G)$ and this group has positive rank. Then the subfield $G$ is first-order definable in $L$ in the language of rings with parameters, using just one universally quantified variable.

## Depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Algebraic extension of fields](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-extension.md)
- [Prime number](../../primes-primality/prime-number.md)
- [Places of a number field](../../algebraic-number-theory/adeles-class-field-theory/places-of-a-number-field/place.md)
- [The local degree is the product of ramification index and inertia degree](../../algebraic-number-theory/discriminants-ramification/completions-of-number-fields-at-finite-places/finrank-adic-completion-eq-ramification.md)
- [Elliptic curves in Weierstrass form](../../../AlgebraicGeometry/algebraic-curves/elliptic-curve-weierstrass.md)
- [Mordell–Weil rank of an elliptic curve](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)

## Proof depends on

- [Simultaneous approximation above one prime detects field membership](simultaneous-prime-approximation-and-field-membership.md)
- [Lagrange's four-square theorem](../../quadratic-forms-sums-of-squares/sums-of-squares/lagrange-four-square-theorem.md)

## Expansion

Separate the local predicate of Theorem 5.11(1) from the denominator estimates for multiples of an infinite-order point in Lemmas 8.1 and 8.2. Check that the same ratio of coordinates approximates the candidate at every place above the chosen prime. Track the passage from squares to the number field using a rational basis, retaining the quantifier bound.

## Sources

- A. Shlapentokh, [*First-order decidability and definability of integers in infinite algebraic extensions of the rational numbers*](https://doi.org/10.1007/s11856-018-1708-y), Israel J. Math. 226 (2018), 579–633, [arXiv:1307.0743v3](https://arxiv.org/pdf/1307.0743v3#page=34), §8, Theorem 8.4 and proof, pp. 34–35; §2.4, pp. 7–8, for the construction; §4, Definition 4.2, p. 17; §5, Theorem 5.11(1), p. 27; §8, Lemmas 8.1–8.2, p. 33.
