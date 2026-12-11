# Bézout rings and domains

A principal ideal ring has one generator for *every* ideal. The Bézout condition asks this only for finitely generated ideals. The difference already occurs inside $\mathbb Q[X]$: the polynomials whose constant coefficient is an integer form a Bézout domain which is not a principal ideal domain (Christensen, Gipson and Kulosman, Proposition 1.1).

## The property and its tests

- [The Bézout property for finitely generated left ideals](bezout-property.md)
- [Two generators suffice to test the Bézout property](two-generator-test.md)
- [Surjective images of commutative Bézout rings](surjective-images.md)

## Divisors and coefficients

- [Writing the gcd of a finite family as a linear combination](gcd-of-a-finite-family.md)
- [Unit common divisors and a linear combination equal to one](coprimality-for-one-pair.md)

## Principal ideals, factorization and modules

- [Every left ideal in a left Noetherian Bézout semiring is principal](noetherian-bezout.md)
- [Four equivalent finiteness and factorization conditions on a Bézout domain](four-pid-criteria.md)
- [Flat modules over a Bézout domain are exactly the torsion-free modules](flatness-and-torsion.md)

## Related reading

- [Principal ideal ring and principal ideal domain](../principal-ideal-ring.md)
- [Bézout’s identity for a greatest common divisor](https://github.com/facebookresearch/atlas-lean/blob/20f373916e0378ad8db601b57425a53a35a9d3bc/graph/roadmap/RingTheory/factorization-domains/euclidean-domains/bezout.md)
- [The greatest common divisor generates the two-element ideal](https://github.com/facebookresearch/atlas-lean/blob/20f373916e0378ad8db601b57425a53a35a9d3bc/graph/roadmap/RingTheory/factorization-domains/euclidean-domains/gcd-generates-pair.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 0ASR](https://stacks.math.columbia.edu/tag/0ASR), Definition 15.126.5(1).
- Katie Christensen, Ryan Gipson and Hamid Kulosman, [*A New Characterization of Principal Ideal Domains*](https://arxiv.org/pdf/1805.10374v1), arXiv:1805.10374v1 (25 May 2018), §1, Proposition 1.1, p. 2, for the subring of rational polynomials.
- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), Theorem 1.8, p. 7, and Exercise 1.23, p. 12, for the integer case of the coefficient identities.
