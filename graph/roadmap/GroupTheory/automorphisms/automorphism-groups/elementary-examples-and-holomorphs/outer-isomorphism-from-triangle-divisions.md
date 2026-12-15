# The triangle-division action gives an outer isomorphism

Let $X=\{1,\dots,6\}$ and let $\mathcal C$ be the set of admissible triangle divisions on $X$. Write $S_X$ and $\operatorname{Sym}(\mathcal C)$ for the [symmetric groups](../symmetric-group.md) of $X$ and $\mathcal C$, respectively.

Relabeling the vertices induces an [isomorphism](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

$$
\rho:S_X\longrightarrow\operatorname{Sym}(\mathcal C).
$$

For any bijection $b:\mathcal C\to X$, the automorphism $g\mapsto b\circ\rho(g)\circ b^{-1}$ of $S_X$ is [outer](../../inner-automorphisms-and-characteristic-subgroups/outer-automorphism-group.md).

## Depends on

- [Admissible triangle divisions](admissible-triangle-divisions.md)
- [Symmetric group: the group of permutations of a set](../symmetric-group.md)
- [Outer automorphism group](../../inner-automorphisms-and-characteristic-subgroups/outer-automorphism-group.md)
- [A group action is a homomorphism to the symmetric group](../../../permutation-groups/group-actions/action-as-homomorphism-to-symmetric-group.md)
- [Isomorphism of groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [There are six admissible triangle divisions](six-admissible-triangle-divisions.md)
- [Normal subgroups of the symmetric group of degree at least five](../../../permutation-groups/symmetric-groups/normal-subgroups-of-symmetric-group.md)
- [First isomorphism theorem for groups](../../../group-basics/first-isomorphism-groups.md)
- [The alternating group of a finite set with at least two elements has index two in the symmetric group](../../../permutation-groups/symmetric-groups/order-of-alternating-group.md)
- [Two permutations of a finite set are conjugate if and only if they have the same cycle type](../../../permutation-groups/symmetric-groups/conjugate-permutations-have-same-cycle-type.md)
- [Alternating group on a finite set](../../../permutation-groups/symmetric-groups/alternating-group.md)

## Expansion

- Define the six mystic pentagons: the two-colorings of the edges of the complete graph on $\{1,\dots,5\}$, up to exchanging the two colors, in which the edges of each color form a $5$-cycle (Howard–Millson–Snowden–Vakil, §1.1).
- Define the bijection from the mystic pentagons to the admissible triangle divisions: the triangle $\{6,A,B\}$ gets the color of the edge $AB$, and a triangle $\{C,D,E\}\subseteq\{1,\dots,5\}$ gets the color opposite to that of the complementary edge $AB$, where $\{A,B\}=\{1,\dots,5\}\setminus\{C,D,E\}$ (Howard–Millson–Snowden–Vakil, §1.2).
- Prove that the transposition $(12)$ acts on $\mathcal C$ as a product of three disjoint transpositions (Howard–Millson–Snowden–Vakil, §1.2).
- Prove that the $3$-cycle $(123)$ in the [alternating group](../../../permutation-groups/symmetric-groups/alternating-group.md) $A_X$ acts nontrivially on $\mathcal C$ (Howard–Millson–Snowden–Vakil, §1.1).

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of S₆, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303; §§1.1–1.2.
