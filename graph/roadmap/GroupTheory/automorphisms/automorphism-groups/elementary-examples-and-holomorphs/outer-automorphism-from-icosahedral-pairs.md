# The action on opposite icosahedral pairs gives an outer automorphism

Let $X=\{1,\dots,6\}$, and let $\mathcal P$ be the set of opposite pairs of antipodally labeled icosahedra with labels $X$. Write $S_X$ and $\operatorname{Sym}(\mathcal P)$ for the [symmetric groups](../symmetric-group.md) of $X$ and $\mathcal P$, respectively.

Relabeling the vertices induces an [isomorphism](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

$$
\rho_{\mathcal P}:S_X\longrightarrow\operatorname{Sym}(\mathcal P).
$$

For any bijection $b:\mathcal P\to X$, the automorphism $g\mapsto b\circ\rho_{\mathcal P}(g)\circ b^{-1}$ of $S_X$ is [outer](../../inner-automorphisms-and-characteristic-subgroups/outer-automorphism-group.md).

## Depends on

- [Antipodally labeled icosahedra](antipodally-labeled-icosahedra.md)
- [Opposite antipodally labeled icosahedra](opposite-antipodally-labeled-icosahedra.md)
- [Symmetric group: the group of permutations of a set](../symmetric-group.md)
- [Outer automorphism group](../../inner-automorphisms-and-characteristic-subgroups/outer-automorphism-group.md)
- [Isomorphism of groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [The twelve antipodally labeled icosahedra form six opposite pairs](six-opposite-icosahedral-pairs.md)
- [The triangle-division action gives an outer isomorphism](outer-isomorphism-from-triangle-divisions.md)
- [A group action is a homomorphism to the symmetric group](../../../permutation-groups/group-actions/action-as-homomorphism-to-symmetric-group.md)
- [Admissible triangle divisions](admissible-triangle-divisions.md)

## Expansion

- Prove that there is an $S_X$-equivariant bijection from $\mathcal P$ to the set of [admissible triangle divisions](admissible-triangle-divisions.md) (stated without proof in Howard, Millson, Snowden and Vakil, 2007, arXiv:0710.5916v1, §1.3).

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of S₆, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303; §1.3.
- arXiv:0710.5916v1 (2007), read; published as *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303.
