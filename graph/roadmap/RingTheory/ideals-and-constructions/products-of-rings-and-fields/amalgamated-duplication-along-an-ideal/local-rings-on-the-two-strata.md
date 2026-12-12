# Localizing the duplication at primes above a base prime

Let $D=R\bowtie I$ for a commutative ring $R$ with identity and a nonzero proper ideal $I$. Let $\mathfrak p$ be prime in $R$, let $I_{\mathfrak p}=IR_{\mathfrak p}$, and write $P_i=\pi_i^{-1}(\mathfrak p)$.

- If $I\not\subseteq\mathfrak p$, the diagonal induces an isomorphism $R_{\mathfrak p}\to D_{P_i}$ for each of the two distinct primes $P_i$.
- If $I\subseteq\mathfrak p$, there is a single prime $P=P_1=P_2$ above $\mathfrak p$, and $D_P$ is canonically isomorphic to $R_{\mathfrak p}\bowtie I_{\mathfrak p}$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)
- [Amalgamated duplication of a ring along an ideal](the-amalgamated-duplication.md)
- [One or two primes over a prime of the base ring](the-primes-over-a-base-prime.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)

## Proof depends on

- [The pullback subring of two ring homomorphisms](../../../local-rings/local-rings-and-residue-fields/subring-of-compatible-pairs.md)
- [Projection kernels of the amalgamated duplication](the-two-projections-and-their-kernels.md)
- [The integral embeddings on either side of the duplication](the-two-integral-embeddings.md)
- [One or two primes over a prime of the base ring](the-primes-over-a-base-prime.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)

## Expansion

The case on the closed locus uses localization of the defining pullback, localization of its quotient ring, and going up to identify the resulting local ring (D’Anna–Fontana, proof of Theorem 3.9(c), pp. 14–15).

## Related results

- [Going up for integral ring maps](https://github.com/facebookresearch/atlas-lean/blob/a128260e9f1199514a1ca5128e81b18d946569ab/graph/roadmap/RingTheory/integral-extensions/krull-cohen-seidenberg-theory/going-up.md)

## Sources

- M. D’Anna and M. Fontana, [*An amalgamated duplication of a ring along an ideal: the basic properties*](https://arxiv.org/pdf/math/0605602v1), arXiv:math/0605602v1, Theorem 3.9(a),(c), pp. 13–14, and the localization argument on pp. 14–15.
