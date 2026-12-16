# Frobenius powers commute with arbitrary intersections

Let $R$ be a regular $F$-finite commutative ring of prime characteristic $p$, and set $q=p^e$ for $e\geq1$. For a family $(J_\lambda)_{\lambda\in L}$ of ideals of $R$,

$$\left(\bigcap_{\lambda\in L}J_\lambda\right)^{[q]}=\bigcap_{\lambda\in L}J_\lambda^{[q]}.$$

The index set is not required to be finite.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Frobenius power of an ideal](bracket-power.md)

## Proof depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Expansion

- Prove that for a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md) $R$, a [module](../../../../Algebra/modules/module.md) $M$ over $R$ that is [finitely generated](../../../modules/finitely-generated-module.md) and [free](../../../../LinearAlgebra/bases-and-dimension/free-module.md), and every family $(J_i)_{i\in I}$ of [ideals](../../ideal.md) of $R$, $\bigcap_{i\in I}J_iM=(\bigcap_{i\in I}J_i)M$ (stated without proof in Blickle, Mustață and Smith, 2007, §2.1, proof of Lemma 2.3).
- Prove that if an $R$-module $M$ is a direct summand of a finitely generated free $R$-module $P$, and $\bigcap_{i\in I}J_iP=(\bigcap_{i\in I}J_i)P$ for every family $(J_i)_{i\in I}$ of ideals of $R$, then $\bigcap_{i\in I}J_iM=(\bigcap_{i\in I}J_i)M$ for every such family (stated without proof in Blickle, Mustață and Smith, 2007, §2.1, proof of Lemma 2.3).
- Define an $R$-module $M$ to be flat if for every injective $R$-[linear map](../../../../Algebra/modules/linear-map.md) $N'\to N$ the induced map $N'\otimes_R M\to N\otimes_R M$ is injective (used without proof in Blickle, Mustață and Smith, 2007, §2).
- Define an $R$-module to be projective if it is a direct summand of a free $R$-module (used without proof in Blickle, Mustață and Smith, 2007, §2.1).
- Define a regular ring as a Noetherian ring $R$ whose [localization](../../../../Algebra/modules/module-localization.md) $R_{\mathfrak p}$ at every prime ideal $\mathfrak p$ is a [regular local ring](../../../local-rings/regular-local-rings/regular-local-ring.md) (used without proof in Blickle, Mustață and Smith, 2007, §2).
- Define a commutative ring $R$ of prime characteristic $p$ to be $F$-finite if the Frobenius morphism $R\to R$, $x\mapsto x^p$, is finite, that is, $R$ is a finitely generated module over itself with scalars acting through $x\mapsto x^p$ (Blickle, Mustață and Smith, 2007, §2).
- Prove that the Frobenius morphism $R\to R$, $x\mapsto x^p$, of a regular commutative ring $R$ of prime characteristic $p$ is flat (used without proof in Blickle, Mustață and Smith, 2007, §2, citing E. Kunz, *Characterizations of regular local rings of characteristic p*, 1969).
- Prove that a [finitely generated](../../../modules/finitely-generated-module.md) flat [module](../../../../Algebra/modules/module.md) over a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md) is projective (used without proof in Blickle, Mustață and Smith, 2007, §2.1, paragraph following Definition 2.2).

## Related results

- [The Frobenius power endomorphism](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md)

## Sources

- M. Blickle, M. Mustață and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/pdf/math/0607660v2), arXiv:math/0607660v2 (1 May 2007), §2.1, paragraph following Definition 2.2, with Lemma 2.3 and its proof, p. 4. The ideal identity is in the paragraph; the lemma supplies its finite-projective module input.
