# The triangle-division action gives an outer isomorphism

Let $X=\{1,\dots,6\}$ and let $\mathcal C$ be the set of admissible triangle divisions on $X$. Write $S_X$ and $\operatorname{Sym}(\mathcal C)$ for the symmetric groups of $X$ and $\mathcal C$, respectively.

Relabeling the vertices induces an isomorphism

$$
\rho:S_X\longrightarrow\operatorname{Sym}(\mathcal C).
$$

For any bijection $b:\mathcal C\to X$, the automorphism $g\mapsto b\circ\rho(g)\circ b^{-1}$ of $S_X$ is outer.

## Depends on

- [Admissible triangle divisions](admissible-triangle-divisions.md)
- [Symmetric group: the group of permutations of a set](../symmetric-group.md)
- [Outer automorphism group](../../inner-automorphisms-and-characteristic-subgroups/outer-automorphism-group.md)
- [A group action is a homomorphism to the symmetric group](../../../permutation-groups/group-actions/action-as-homomorphism-to-symmetric-group.md)

## Proof depends on

- [There are six admissible triangle divisions](six-admissible-triangle-divisions.md)
- [Normal subgroups of the symmetric group of degree at least five](../../../permutation-groups/symmetric-groups/normal-subgroups-of-symmetric-group.md)
- [First isomorphism theorem for groups](../../../group-basics/first-isomorphism-groups.md)
- [The alternating group of a finite set with at least two elements has index two in the symmetric group](../../../permutation-groups/symmetric-groups/order-of-alternating-group.md)
- [Two permutations of a finite set are conjugate if and only if they have the same cycle type](../../../permutation-groups/symmetric-groups/conjugate-permutations-have-same-cycle-type.md)
- Howard–Millson–Snowden–Vakil, §§1.1–1.2, the inclusion obtained from the six mystic pentagons and the triangle-action isomorphism, including the displayed image of $(12)$.

## Expansion

Attach:

- a page defining the six mystic pentagons of Howard–Millson–Snowden–Vakil, §1.1, and the bijection between them and the admissible triangle divisions, from which §1.2 reads off the image $(a\,d)(b\,c)(e\,f)$ of $(12)$;
- a proof of the actions of $(12)$ and $(123)$ on $\mathcal C$, which §1.2 reports as verified visually;
- an element of the [alternating group](../../../permutation-groups/symmetric-groups/alternating-group.md) $A_X$ that acts nontrivially on $\mathcal C$, to exclude the kernel $A_X$; that $(12)$ acts nontrivially excludes only the kernel $S_X$.

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of S₆, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303; §§1.1–1.2.
