# Frobenius powers commute with arbitrary intersections

Let $R$ be a regular $F$-finite commutative ring of prime characteristic $p$, and set $q=p^e$ for $e\geq1$. For a family $(J_\lambda)_{\lambda\in L}$ of ideals of $R$,

$$\left(\bigcap_{\lambda\in L}J_\lambda\right)^{[q]}=\bigcap_{\lambda\in L}J_\lambda^{[q]}.$$

The index set is not required to be finite.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Frobenius power of an ideal](bracket-power.md)
- [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md)
- [Regular local ring](../../../../local-rings/regular-local-rings/regular-local-ring.md)

## Proof depends on

- [The Frobenius map of a regular $F$-finite ring is finite projective](frobenius-is-finite-projective-on-a-regular-f-finite-ring.md)
- [Multiplication of a projective module by ideals commutes with intersections](../../../../modules/projective-modules-and-intersections-of-ideals.md)
- [Module over a semiring](../../../../../Algebra/modules/module.md)
- [Finitely generated module](../../../../modules/finitely-generated-module.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Expansion

Lemma 2.3 reduces the intersection identity for a finite projective module to the finite free case by taking a direct summand. Its application here needs $R$, with scalars acting through the Frobenius iterate, to be finite projective; flatness alone is not the arbitrary-intersection argument. Two pages now carry these two inputs: [the Frobenius map is finite projective](frobenius-is-finite-projective-on-a-regular-f-finite-ring.md), and [multiplication by ideals commutes with intersections](../../../../modules/projective-modules-and-intersections-of-ideals.md) for every projective module. The steps below are those of the cited proof.

- Prove that for a [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md) $R$, a [module](../../../../../Algebra/modules/module.md) $M$ over $R$ that is [finitely generated](../../../../modules/finitely-generated-module.md) and [free](../../../../../LinearAlgebra/bases-and-dimension/free-module.md), and every family $(J_i)_{i\in I}$ of [ideals](../../ideal.md) of $R$, $\bigcap_{i\in I}J_iM=(\bigcap_{i\in I}J_i)M$ (stated without proof in Blickle, Mustață and Smith, 2008, §2.1, proof of Lemma 2.3, p. 46).
- Prove that if an $R$-module $M$ is a direct summand of a finitely generated free $R$-module $P$, and $\bigcap_{i\in I}J_iP=(\bigcap_{i\in I}J_i)P$ for every family $(J_i)_{i\in I}$ of ideals of $R$, then $\bigcap_{i\in I}J_iM=(\bigcap_{i\in I}J_i)M$ for every such family (stated without proof in Blickle, Mustață and Smith, 2008, §2.1, proof of Lemma 2.3, p. 46).
- Prove that a [finitely generated](../../../../modules/finitely-generated-module.md) projective [module](../../../../../Algebra/modules/module.md) over a ring $R$ is a direct summand of a finitely generated free $R$-module (stated without proof in Blickle, Mustață and Smith, 2008, §2.1, proof of Lemma 2.3, p. 46).
- Define an $R$-module $M$ to be flat if for every exact sequence $N_1\to N_2\to N_3$ of $R$-modules the sequence $M\otimes_R N_1\to M\otimes_R N_2\to M\otimes_R N_3$ is exact (The Stacks project authors, 2026, Tag 00HB, Definition 10.39.1).
- Define an $R$-module $P$ to be projective if for every exact sequence $N_1\to N_2\to N_3$ of $R$-modules the sequence $\operatorname{Hom}_R(P,N_1)\to\operatorname{Hom}_R(P,N_2)\to\operatorname{Hom}_R(P,N_3)$ is exact (The Stacks project authors, 2026, Tag 05CE, Definition 10.77.1).
- Define a regular ring as a [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md) $R$ whose [localization](../../../../../Algebra/modules/module-localization.md) $R_{\mathfrak p}$ at every prime ideal $\mathfrak p$ is a [regular local ring](../../../../local-rings/regular-local-rings/regular-local-ring.md) (The Stacks project authors, 2026, Tag 00OD, Definition 10.110.7).
- Define a commutative ring $R$ of prime characteristic $p$ to be $F$-finite if the Frobenius morphism $R\to R$, $x\mapsto x^p$, is finite, that is, $R$ is a finitely generated module over itself with scalars acting through $x\mapsto x^p$ (Blickle, Mustață and Smith, 2008, §2, p. 44).
- Find a source for the flatness of the Frobenius morphism $R\to R$, $x\mapsto x^p$, of a regular commutative ring $R$ of prime characteristic $p$; Blickle, Mustață and Smith cite E. Kunz, *Characterizations of regular local rings of characteristic p* (1969), for it.
- Prove that a [finitely generated](../../../../modules/finitely-generated-module.md) flat [module](../../../../../Algebra/modules/module.md) over a [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md) is projective (stated without proof in Blickle, Mustață and Smith, 2008, §2.1, paragraph following Definition 2.2, p. 45).
- Prove that a regular $F$-finite commutative ring $R$ of prime characteristic $p$ is a finitely generated module over itself through $F^e:x\mapsto x^{p^e}$, and is flat through $F^e$ once the Frobenius morphism is flat (stated without proof in Blickle, Mustață and Smith, 2008, §2, p. 44, and §2.1, paragraph following Definition 2.2, p. 45).
- Prove that, viewing $R$ as a module over itself through $F^e:x\mapsto x^{p^e}$, one has $J\cdot(F^e)_*R=J^{[q]}$ for every ideal $J$ of $R$, so that the finitely generated projective case applied to $M=(F^e)_*R$ gives the statement (stated without proof in Blickle, Mustață and Smith, 2008, §2, p. 44, and §2.1, paragraph following Definition 2.2, p. 45).

## Related results

- [The Frobenius power endomorphism](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md)

## Sources

- M. Blickle, M. Mustață and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/pdf/math/0607660v2), arXiv:math/0607660v2 (1 May 2007), §2.1, paragraph following Definition 2.2, with Lemma 2.3 and its proof, p. 4. The ideal identity is in the paragraph; the lemma supplies its finite-projective module input.
- M. Blickle, M. Mustață and K. E. Smith, *Discreteness and rationality of F-thresholds*, Michigan Math. J. 57 (2008), 43–61, the published version of the preceding entry: §2, p. 44, and §2.1, the paragraph following Definition 2.2, Lemma 2.3 and its proof, pp. 45–46.
- The Stacks project authors, *The Stacks project*, 2026, <https://stacks.math.columbia.edu>, Tags 00HB, 05CE and 00OD.
