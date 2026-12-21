# Frobenius roots commute with completion of a local ring

Let $(R,\mathfrak m)$ be a regular $F$-finite commutative local ring of prime characteristic $p$, let $q=p^e$ with $e\geq1$, and let $\widehat R$ be the $\mathfrak m$-adic completion. For an ideal $I$ of $R$,

$$ (I\widehat R)^{[1/q]}=I^{[1/q]}\widehat R $$

as ideals of $\widehat R$. Both products with $\widehat R$ denote extension of an ideal. This comparison starts with an ideal in the local ring.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Local ring](../../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Regular local ring](../../../../local-rings/regular-local-rings/regular-local-ring.md)
- [The adic completion of a Noetherian ring is flat over the ring](../../../../local-rings/adic-and-derived-completion/adic-completion/completion-flat.md), for its description of the completed ring as compatible residues modulo powers of the ideal.
- [The least ideal defining a Frobenius root](least-root.md)
- [An $F$-finite ring](f-finite.md)

## Proof depends on

- [Computing a Frobenius root from coefficients in a basis](basis-coefficients.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Kaplansky's theorem on projective modules over local rings](../../../../modules/kaplansky-projective-local-free.md), for the passage from projectivity to freeness in the local case.
- [A regular $F$-finite local ring is free over its $q$th powers](local-frobenius-free.md)
- [A basis over $q$th powers persists under completion](completion-basis.md)
- [Prime number](../../../../../NumberTheory/primes-primality/prime-number.md)

## Expansion

- Prove that the completion $\widehat R$ of a regular $F$-finite local ring of [prime](../../../../../NumberTheory/primes-primality/prime-number.md) characteristic $p$ (so $p\cdot1=0$) is $F$-finite (Blickle, Mustață and Smith, 2007, arXiv:math/0607660v2, Example 2.1, p. 3).
- Prove that the completion $\widehat R$ of a regular local ring is regular (stated without proof in Blickle, Mustață and Smith, 2007, arXiv:math/0607660v2, Example 2.1, p. 3).

## Related results

- [The Frobenius power endomorphism](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md)

## Sources

- M. Blickle, M. Mustață and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/pdf/math/0607660v2), arXiv:math/0607660v2 (1 May 2007), §2.1, Lemma 2.7(2) and its proof, p. 6, referring to the completion argument in Example 2.1, p. 3.
