# Banach G-module and coefficient module

For a locally compact second countable group $G$, a Banach $G$-module is a Banach space with a linear isometric action of $G$, and a coefficient $G$-module is the dual of a separable continuous Banach $G$-module.

**Definition.** Let $G$ be a locally compact second countable (lcsc) Hausdorff topological group.

1. A **Banach $G$-module** is a real Banach space $V$ equipped with a linear representation $\pi \colon G \to \mathrm{Isom}(V)$ by linear isometries.
2. A Banach $G$-module $V$ is **continuous** if the action map $G \times V \to V$ is jointly continuous (equivalently, every orbit map $g \mapsto \pi(g)v$ is norm-continuous).
3. A **coefficient $G$-module** is a Banach $G$-module $V$ equipped with an isometric identification $V = (V^\flat)'$ as the topological dual of a separable continuous Banach $G$-module $V^\flat$, where $G$ acts on $V$ by the contragredient isometric action $(\pi(g)\varphi)(w) = \varphi(\pi(g^{-1})w)$.
4. A coefficient $G$-module $V$ is **semi-separable** if there exists a separable coefficient $G$-module $U$ and an injective dual $G$-morphism $V \to U$. Here $U$ is separable in norm. The morphism is a bounded $G$-equivariant linear map that is the adjoint of a bounded map $U^\flat\to V^\flat$ between the specified preduals. Its image need not be norm-closed.

## Depends on

- [Topological group](../../../Topology/topological-groups/topological-group.md)
- [Action of a monoid or a group on a set](../../permutation-groups/group-actions/group-action.md)
- [Normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)

## Proof depends on

None.

## Sources

- Nicolas Monod, *On the bounded cohomology of semi-simple groups, S-arithmetic groups and products*, J. Reine Angew. Math. 640 (2010), 167–202, [DOI 10.1515/CRELLE.2010.024](https://doi.org/10.1515/CRELLE.2010.024); [arXiv:0710.5361v1](https://arxiv.org/abs/0710.5361v1), Section 3.A and Section 3.C, Definition 3.11.
- Nicolas Monod, *Continuous Bounded Cohomology of Locally Compact Groups*, Lecture Notes in Mathematics, vol. 1758, Springer (2001), [DOI 10.1007/b80626](https://doi.org/10.1007/b80626).
