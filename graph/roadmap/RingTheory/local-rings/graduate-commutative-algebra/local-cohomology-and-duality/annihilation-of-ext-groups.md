# Annihilation of Ext groups

Let $R$ be a [ring](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md), let $M$ and $N$ be [$R$-modules](../../../../Algebra/modules/module.md), and let $x \in R$.
If $xN=0$ or $xM=0$, then $x$ annihilates the
[Ext group](ext-groups-of-modules.md) $\operatorname{Ext}^i_R(M,N)$ for every
integer $i$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Ext groups of modules](ext-groups-of-modules.md)

## Expansion

Proof inputs:
- Prove that a map of modules induces maps on $\operatorname{Ext}$ groups independent of the chosen comparison of free resolutions, using homotopy invariance of cohomology (Stacks Section 10.71); apply it to multiplication by $x$ on $M$ or on $N$.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.71 (Ext groups), Lemma 10.71.8.
