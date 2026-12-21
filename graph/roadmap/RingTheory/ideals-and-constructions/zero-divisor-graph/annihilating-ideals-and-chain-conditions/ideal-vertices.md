# The graph of ideals with nonzero annihilator

Let $R$ be a commutative ring with identity. The annihilator of an ideal $I$ is the ideal $\operatorname{Ann}_R(I)=\{r\in R:rx=0\text{ for all }x\in I\}$. An *annihilating ideal* is one killed by some nonzero ideal: $IJ=0$ for some $J\ne0$. Here $IJ=0$ means every product of an element of $I$ with an element of $J$ vanishes.

In the annihilating-ideal graph $\mathbb{AG}(R)$ the vertices are the **nonzero** annihilating ideals, equivalently the nonzero ideals with nonzero annihilator. Distinct vertices $I,J$ are adjacent exactly when $IJ=0$. Thus $I^2=0$ for $I\ne0$ makes $I$ a vertex without giving it a loop.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

None; this is a definition.

## Expansion

Use a nonzero element of the annihilator to obtain a nonzero principal ideal killing the given ideal. Package the symmetric product-zero relation on distinct vertices as a simple graph.

## Sources

- M. Behboodi and Z. Rakeei, [*The Annihilating-Ideal Graph of Commutative Rings I*](https://arxiv.org/pdf/0808.3187v2), arXiv:0808.3187v2 (23 February 2011), p. 2, ring convention and graph definition, and §1, p. 3, notation for annihilators.
- Behboodi and Rakeei, *The Annihilating-Ideal Graph of Commutative Rings I*, *Journal of Algebra and Its Applications* 10 (2011), 727–739 (not read; unverified)
