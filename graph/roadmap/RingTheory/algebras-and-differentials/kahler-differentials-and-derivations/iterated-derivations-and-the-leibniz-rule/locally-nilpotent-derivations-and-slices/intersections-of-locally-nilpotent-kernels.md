# Intersections of kernels of locally nilpotent derivations are factorially closed

**Lemma (Daigle, §3, Lemma 3.1, pp. 8–9).** Let $B$ be a commutative integral domain of characteristic zero, and let $\Delta$ be any set of locally nilpotent derivations of $B$. Write $A_\Delta$ for the set of elements of $B$ annihilated by every derivation in $\Delta$. If $x,y\in B$ have a nonzero product in $A_\Delta$, then both $x$ and $y$ belong to $A_\Delta$.

## Depends on

- [The additive order of one determines the characteristic](../../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/characteristic-from-the-identity.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../../Algebra/rings-and-fields/domain.md)
- [Local nilpotence of a derivation](local-nilpotence.md)

## Proof depends on

- [Factors of nonzero constants of a locally nilpotent derivation](kernel-factors.md)

## Proof

For each $D\in\Delta$, the product $xy$ belongs to $\ker D$. If $D$ is nonzero, factorial closedness of its kernel puts both factors in $\ker D$. The zero derivation annihilates both factors as well. Thus every derivation in $\Delta$ annihilates $x$ and $y$.

## Sources

- Daniel Daigle, [*Locally nilpotent derivations and the structure of rings*](https://arxiv.org/pdf/1806.10742v1), *Journal of Pure and Applied Algebra* **224** (2020), no. 4, 106201, DOI `10.1016/j.jpaa.2019.106201`. Locator in arXiv:1806.10742v1: §3, Lemma 3.1 and its proof, pp. 8–9, for the factorial closedness of intersections of kernels.
