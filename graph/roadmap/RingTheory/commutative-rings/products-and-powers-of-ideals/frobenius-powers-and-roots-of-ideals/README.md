# Frobenius powers and roots of ideals

Fix a prime power $q$ in a regular $F$-finite ring of characteristic $p$, with $q$ a power of $p$. The bracket power of an ideal uses $q$th powers of individual elements. The root operation asks a different question: which ideal is least among those whose bracket powers contain the given ideal? Intersections give the existence argument; when a basis over the $q$th-power subring is available, its coefficients compute the root.

## Bracket powers and existence of roots

- [Frobenius power of an ideal](bracket-power.md)
- [Generators and iteration of Frobenius powers](generators-and-iteration.md)
- [Frobenius powers commute with arbitrary intersections](intersections.md)
- [The least ideal defining a Frobenius root](least-root.md)

## Operations on roots

- [Frobenius roots preserve inclusion and sums](inclusion-and-sums.md)
- [A product bound for Frobenius roots](products.md)
- [Comparison with two successive Frobenius roots](successive-roots.md)
- [An ordinary ideal power inside a higher Frobenius-root bound](ordinary-powers.md)

## Computing and changing the ring

- [An $F$-finite ring](f-finite.md)
- [A regular $F$-finite local ring is free over its $q$th powers](local-frobenius-free.md)
- [A basis over $q$th powers persists under completion](completion-basis.md)
- [Computing a Frobenius root from coefficients in a basis](basis-coefficients.md)
- [Frobenius roots commute with localization](localization.md)
- [Frobenius roots commute with completion of a local ring](completion.md)

## Related results

For the map on individual elements see [The Frobenius power endomorphism](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md). Compare the different constructions [The symbolic power of a prime ideal](https://github.com/facebookresearch/atlas-lean/blob/6ad3f10ab014f0e1a3640e1126c5a621a31529c8/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/symbolic-powers-of-prime-ideals/symbolic-power.md), [Divided-power operations on an ideal](https://github.com/facebookresearch/atlas-lean/blob/e3afcd7e746ac0f99fc51e95d6dadd401c3b6bbb/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/divided-powers-on-ideals/operations-on-an-ideal.md) and [Ratliff–Rush closure of an ideal](https://github.com/facebookresearch/atlas-lean/blob/4b128f1d4e8bc1d11e222801d5533077a328f990/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/ratliff-rush-closure-and-ideal-powers/closure.md).

## Sources

- M. Blickle, M. Mustață and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/pdf/math/0607660v2), arXiv:math/0607660v2 (1 May 2007), §2 notation and §2.1, pp. 3–6, especially Definition 2.2, Lemma 2.4, Proposition 2.5 and Lemma 2.7.

- M. Blickle, M. Mustață and K. E. Smith, *Discreteness and rationality of F-thresholds*, Michigan Math. J. 57 (2008), 43–61; [arXiv:math/0607660v2](https://arxiv.org/pdf/math/0607660v2) (1 May 2007), §2, standing notation and Example 2.1, arXiv p. 3; §2.1, proof of Lemma 2.7(2), arXiv p. 6.
