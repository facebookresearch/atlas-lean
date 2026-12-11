# Residue fields are unchanged on both sheets of the duplication

Let $R$ be a commutative ring with identity, $0\ne I\subsetneq R$ an ideal, and $D=R\bowtie I$. If $\mathfrak p$ is a prime of $R$ and $P$ is any prime of $D$ contracting to $\mathfrak p$ along the diagonal, then the induced map

$$
\kappa_R(\mathfrak p)\longrightarrow\kappa_D(P)
$$

is an isomorphism. This applies both to the single prime over $\mathfrak p$ when $I\subseteq\mathfrak p$ and to each of the two primes otherwise.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)
- [Amalgamated duplication of a ring along an ideal](the-amalgamated-duplication.md)
- [One or two primes over a prime of the base ring](the-primes-over-a-base-prime.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Projection kernels of the amalgamated duplication](the-two-projections-and-their-kernels.md)
- [One or two primes over a prime of the base ring](the-primes-over-a-base-prime.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/quotient-ring.md)
- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)

## Expansion

The proof identifies the quotient by each inverse-image prime with $R/\mathfrak p$ before passing to residue fields (D’Anna–Fontana, Remark 3.4, p. 10, and proof of Theorem 3.6(b),(c), p. 12).

## Related results

- [First isomorphism theorem for commutative rings](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/first-isomorphism-theorem-for-rings.md)

## Sources

- M. D’Anna and M. Fontana, [*An amalgamated duplication of a ring along an ideal: the basic properties*](https://arxiv.org/pdf/math/0605602v1), arXiv:math/0605602v1, Theorem 3.6(b),(c), pp. 11–12, and the quotient identifications in its proof on p. 12.
