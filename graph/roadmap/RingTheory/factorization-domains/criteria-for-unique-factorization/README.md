# Criteria for unique factorization

Primality and irreducibility need not agree. In $\mathbb Z[\sqrt{-5}]$, the irreducible element $2$ divides $(1+\sqrt{-5})(1-\sqrt{-5})$ but divides neither factor (Gathmann, Example 8.3(b)). Kaplansky tests unique factorization by looking for prime elements in prime ideals. Nagata tests it by inverting prime elements and keeping track of which factorizations can be recovered.

## Elements and ideals

- [Prime elements in a commutative monoid with zero](../../../Algebra/divisibility-and-gcd/prime-elements.md)
- [Irreducible elements in a monoid](../../../Algebra/divisibility-and-gcd/irreducible-elements.md)
- [Unique factorization tested by products of primes](prime-factor-test.md)
- [Kaplansky’s prime-ideal criterion for unique factorization](kaplansky-criterion.md)

## Localizing and recovering factorization

- [Prime elements that remain nonzero nonunits after localization](primes-after-localization.md)
- [Irreducible elements stay irreducible or become units after localizing at primes](irreducibles-after-prime-localization.md)
- [Primality of an irreducible detected after localizing at primes](primality-after-prime-localization.md)
- [An atomic domain is a UFD if and only if every irreducible is prime](atomic-ufd-iff-irreducibles-prime.md)
- [Localization preserves unique factorization of the multiplicative monoid](localization-preserves-factorization.md)
- [Strict divisibility is well-founded in a Noetherian semiring domain](noetherian-strict-divisibility.md)
- [Nagata’s one-prime test in a Noetherian domain](nagata-one-prime.md)
- [Nagata’s criterion for localization at a family of primes](nagata-prime-generated.md)

## Related criteria

- [A Noetherian integral domain is a unique factorization domain if and only if every height-one prime ideal is principal](../noetherian-domain-ufd-iff-height-one-primes-principal.md)
- [Four equivalent finiteness and factorization conditions on a Bézout domain](https://github.com/facebookresearch/atlas-lean/blob/4dd3da490d1aedf4feb60d03706692ccd1b6a0a7/graph/roadmap/RingTheory/factorization-domains/b-zout-rings-and-domains/four-pid-criteria.md)

## Sources

- Andreas Gathmann, [*Commutative Algebra*](https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf), TU Kaiserslautern course notes, 2013/14, Proposition and Definition 8.1, pp. 69–70, and Example 8.3(b), p. 70.
- Jim Coykendall and Felix Gotti, [*Atomicity in Integral Domains*](https://arxiv.org/pdf/2406.02503v1), arXiv:2406.02503v1 (4 June 2024), Theorem 2, p. 3.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 034O](https://stacks.math.columbia.edu/tag/034O), Algebra §10.120, especially Lemmas 10.120.3, 10.120.5 and 10.120.7.
