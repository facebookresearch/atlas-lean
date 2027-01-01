# The triangle-division action gives an outer isomorphism

Let $X=\{1,\ldots,6\}$, and let $\mathcal C$ be the set of [admissible triangle divisions](admissible-triangle-divisions.md) on $X$, with the two parts of each division unordered. Write $S_X$ and $\operatorname{Sym}(\mathcal C)$ for the [symmetric groups](../symmetric-group.md) of $X$ and $\mathcal C$, respectively. For $g\in S_X$, let $\rho(g)$ act on a division by replacing each triangle $T$ in each part with $\{g(x):x\in T\}$.

The resulting map is a group [isomorphism](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

$$
\rho:S_X\longrightarrow\operatorname{Sym}(\mathcal C).
$$

For every bijection $b:\mathcal C\to X$, the automorphism $g\mapsto b\circ\rho(g)\circ b^{-1}$ of $S_X$ is [outer](../../inner-automorphisms-and-characteristic-subgroups/outer-automorphism-group.md): it is not conjugation by any element of $S_X$.

## Proof

Relabeling preserves disjointness and takes the faces of each tetrahedron to the faces of another tetrahedron, so it preserves admissibility. Relabeling by the identity does nothing, and successive relabelings compose as the vertex permutations do. Thus this is a group action, and $\rho$ is its associated homomorphism.

The kernel is normal in $S_X$, so it is the trivial subgroup, the alternating group $A_X$, or $S_X$. The $3$-cycle $(123)$ belongs to $A_X$ but [moves an admissible triangle division](three-cycle-moves-triangle-division.md). Consequently the kernel is trivial. Since $X$ and $\mathcal C$ both have six elements, the two symmetric groups both have order $6!$, so $\rho$ is an isomorphism.

Now suppose the transposition $(12)$ fixed a division. It fixes the triangle $\{1,2,3\}$, so it must preserve both parts, not interchange them. For any distinct $u,v\in X\setminus\{1,2\}$, it exchanges the faces $\{1,u,v\}$ and $\{2,u,v\}$ of the tetrahedron on $\{1,2,u,v\}$, so those faces are in the same part. Tetrahedron balance then puts the other two faces, $\{1,2,u\}$ and $\{1,2,v\}$, together in the other part. Varying $u$ and $v$ puts all four triangles through $\{1,2\}$ in one part, contradicting [the two-per-part count](triangle-division-pair-balance.md).

Thus $\rho((12))$ has order two and no fixed point on the six divisions. It is a product of three disjoint transpositions, and relabeling the divisions by $b$ preserves that cycle type. Conjugation in $S_X$ preserves cycle type, so no inner automorphism can send $(12)$ to this image.

## Depends on

- [Admissible triangle divisions](admissible-triangle-divisions.md)
- [Symmetric group: the group of permutations of a set](../symmetric-group.md)
- [Isomorphism of groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Outer automorphism group](../../inner-automorphisms-and-characteristic-subgroups/outer-automorphism-group.md)

## Proof depends on

- [A group action is a homomorphism to the symmetric group](../../../permutation-groups/group-actions/action-as-homomorphism-to-symmetric-group.md)
- [There are six admissible triangle divisions](six-admissible-triangle-divisions.md)
- [Alternating group on a finite set](../../../permutation-groups/symmetric-groups/alternating-group.md)
- [Normal subgroups of the symmetric group of degree at least five](../../../permutation-groups/symmetric-groups/normal-subgroups-of-symmetric-group.md)
- [The 3-cycle $(123)$ moves an admissible triangle division](three-cycle-moves-triangle-division.md)
- [Each pair of vertices lies in two triangles of each part](triangle-division-pair-balance.md)
- [Two permutations of a finite set are conjugate if and only if they have the same cycle type](../../../permutation-groups/symmetric-groups/conjugate-permutations-have-same-cycle-type.md)

## Remarks

See [Transposition images in the six-object actions](transposition-images-in-the-six-object-actions.md) for the comparison with the action on opposite pairs of labeled icosahedra.

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of S₆, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303. In arXiv:0710.5916v1 (2007), §1.2, p. 2, gives the triangle action and the transposition image; §1.1, pp. 1–2, gives the corresponding pentagon calculations.
