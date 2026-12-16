# Undecidability of the domino problem passes from a finitely generated subgroup to the group

Undecidability of the [domino problem](domino-problem-of-a-group.md) for a [finitely generated](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md) [subgroup](../../../GroupTheory/group-basics/subgroup.md) $H$ of a finitely generated [group](../../../GroupTheory/group-basics/group.md) $G$ entails undecidability of the domino problem for $G$.

## Depends on

- [Domino problem of a finitely generated group](domino-problem-of-a-group.md)
- [Group](../../../GroupTheory/group-basics/group.md)
- [Finitely generated group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Subgroup](../../../GroupTheory/group-basics/subgroup.md)

## Proof depends on

None.

## Expansion

- Define a $G$-SFT $X_G$ from an $H$-SFT $X_H$ by imposing on $G$ the same finite forbidden patterns that define $X_H$ (Ballier and Stein, 2018, arXiv:1311.4222v4, Lemma 4.1).
- Prove that restriction to $H$ sends each configuration in $X_G$ to a configuration in $X_H$ (stated without proof in Ballier and Stein, 2018, arXiv:1311.4222v4, Section 4, proof of Lemma 4.1).
- Define $c'(th)=c(h)$ for $c\in X_H$, $h\in H$, and $t$ in a chosen set of representatives of the left cosets of $H$ in $G$ (Ballier and Stein, 2018, arXiv:1311.4222v4, Lemma 4.1).
- Prove that the configuration $c'$ belongs to $X_G$ (Ballier and Stein, 2018, arXiv:1311.4222v4, Lemma 4.1).
- Prove that the transformation of forbidden patterns defining $X_H$ into those defining $X_G$ is computable (used without proof in Ballier and Stein, 2018, arXiv:1311.4222v4, Section 4, proof of Lemma 4.1).

## Sources

A. Ballier and M. Stein, The domino problem on groups of polynomial growth, Groups, Geometry, and Dynamics 12 (2018), no. 1, 93–105, 2018, [published article](https://doi.org/10.4171/GGD/439): Lemma 4.1, using the numbering of [arXiv:1311.4222v4](https://arxiv.org/abs/1311.4222v4).
- Ballier and Stein, arXiv:1311.4222v4 (2018), read; published as the work cited above.
