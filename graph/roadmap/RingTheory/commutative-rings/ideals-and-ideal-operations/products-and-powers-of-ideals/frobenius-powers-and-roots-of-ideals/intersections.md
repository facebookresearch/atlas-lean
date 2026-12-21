# Frobenius powers commute with arbitrary intersections

Let $R$ be a regular $F$-finite commutative ring of prime characteristic $p$, and set $q=p^e$ for $e\geq1$. For a family $(J_\lambda)_{\lambda\in L}$ of ideals of $R$,

$$\left(\bigcap_{\lambda\in L}J_\lambda\right)^{[q]}=\bigcap_{\lambda\in L}J_\lambda^{[q]}.$$

The index set is not required to be finite.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Frobenius power of an ideal](bracket-power.md)

## Proof depends on

- [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Module over a semiring](../../../../../Algebra/modules/module.md)
- [Finitely generated module](../../../../modules/finitely-generated-module.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Expansion

Lemma 2.3 reduces the intersection identity for a finite projective module to the finite free case by taking a direct summand. Its application here needs $R$, with scalars acting through the Frobenius iterate, to be finite projective; flatness alone is not the arbitrary-intersection argument.

## Related results

- [The Frobenius power endomorphism](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md)

## Sources

- M. Blickle, M. Mustață and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/pdf/math/0607660v2), arXiv:math/0607660v2 (1 May 2007), §2.1, paragraph following Definition 2.2, with Lemma 2.3 and its proof, p. 4. The ideal identity is in the paragraph; the lemma supplies its finite-projective module input.
