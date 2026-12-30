# Primes containing the generator of a simple extension inside the fraction field

Let $A$ be a universally catenary integral domain: $A$ is Noetherian, and in every finitely generated $A$-algebra saturated chains of primes between the same two primes have the same length. Let $K$ be its fraction field. Let $y\in K$, let $C=A[y]\subseteq K$, let $\mathfrak Q$ be a prime ideal of $C$ with $y\in\mathfrak Q$, and put $\mathfrak p=\mathfrak Q\cap A$. Then $A/\mathfrak p\to C/\mathfrak Q$ is an isomorphism and

$$
\operatorname{ht}\mathfrak Q=\operatorname{ht}\mathfrak p .
$$

In particular $\mathfrak p$ has height one if $y\ne0$ and $\mathfrak Q$ is minimal among the primes of $C$ that contain $y$.

## Depends on

- [Height of a prime ideal](../../../local-rings/krull-dimension/height-of-prime-ideal.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)

## Proof depends on

- [A prime minimal over a nonzerodivisor of a Noetherian ring has height one](../../../local-rings/krull-dimension/height-one-minimal-prime-over-nonzerodivisor.md)
- [Krull's height theorem for commutative Noetherian rings](../../../local-rings/krull-height-theorem.md)
- [Hilbert basis theorem: a polynomial ring over a commutative Noetherian ring is Noetherian](../../../noetherian-and-artinian-rings/hilbert-basis-theorem.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [A prime of a Noetherian ring has height at most r exactly when it is minimal over an ideal with r generators](../../../local-rings/krull-dimension/height-at-most-r-iff-minimal-over-r-generators.md)

## Expansion

A good expansion writes $C$ as a quotient of the polynomial ring $A[X]$ by a prime of height one and compares heights in $A[X]$, which is catenary.

## Sources

- H. Matsumura, *Commutative Ring Theory*, Theorem 15.6, as cited in N. Epstein and J. Shapiro, *Perinormality — a generalization of Krull domains*, <https://arxiv.org/abs/1501.03411v4>, p. 8 (not read; unverified), for the dimension formula, of which this is a special case. The proof is derived here.
