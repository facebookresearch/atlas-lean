# Transposition images in the six-object actions

Let $X=\{1,\dots,6\}$. Let $\mathcal C$ be the set of admissible triangle divisions on $X$, and let $\mathcal P$ be the set of opposite pairs of antipodally labeled icosahedra with labels $X$. Let $Y$ be either $\mathcal C$ or $\mathcal P$.

Fix $\rho_Y:S_X\to\operatorname{Sym}(Y)$ given by [The triangle-division action gives an outer isomorphism](outer-isomorphism-from-triangle-divisions.md) when $Y=\mathcal C$, or by [The action on opposite icosahedral pairs gives an outer automorphism](outer-automorphism-from-icosahedral-pairs.md) when $Y=\mathcal P$.

Let $T_X$ be the set of [transpositions](../../../permutation-groups/symmetric-groups/cycles-and-transpositions/transposition.md) in $S_X$, and let $U_Y$ be the set of products of three disjoint transpositions in $\operatorname{Sym}(Y)$. Then

$$
\rho_Y(T_X)=U_Y,
\qquad
\rho_Y^{-1}(U_Y)=T_X.
$$

## Depends on

- [Admissible triangle divisions](admissible-triangle-divisions.md)
- [Antipodally labeled icosahedra](antipodally-labeled-icosahedra.md)
- [Opposite antipodally labeled icosahedra](opposite-antipodally-labeled-icosahedra.md)
- [Symmetric group: the group of permutations of a set](../symmetric-group.md)
- [Full cycle type of a permutation of a finite set, fixed points included](../../../permutation-groups/symmetric-groups/permutation-cycle-type.md)
- [Two permutations of a finite set are conjugate if and only if they have the same cycle type](../../../permutation-groups/symmetric-groups/conjugate-permutations-have-same-cycle-type.md)
- [The triangle-division action gives an outer isomorphism](outer-isomorphism-from-triangle-divisions.md)
- [The action on opposite icosahedral pairs gives an outer automorphism](outer-automorphism-from-icosahedral-pairs.md)
- [Transposition](../../../permutation-groups/symmetric-groups/cycles-and-transpositions/transposition.md)

## Proof depends on

- [Two permutations of a finite set are conjugate if and only if they have the same cycle type](../../../permutation-groups/symmetric-groups/conjugate-permutations-have-same-cycle-type.md)
- [Number of transpositions in the symmetric group](../../../../Probability/random-walks/recurrence-and-walks-on-graphs-and-groups/random-walks-on-finite-groups/two-mul-card-is-swap.md)

## Expansion

- Prove that $|U_Y|=15$ (not covered in Howard, Millson, Snowden and Vakil, 2007, arXiv:0710.5916v1, §§1.1–1.3).
- Prove that $\rho_{\mathcal C}((12))$ is a product of three disjoint transpositions in $\operatorname{Sym}(\mathcal C)$ (stated without proof in Howard, Millson, Snowden and Vakil, 2007, arXiv:0710.5916v1, §1.2).
- Prove that $\rho_{\mathcal P}((12))$ is a product of three disjoint transpositions in $\operatorname{Sym}(\mathcal P)$ (not covered in Howard, Millson, Snowden and Vakil, 2007, arXiv:0710.5916v1, §1.3).

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of S₆, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303; §§1.1–1.3.
- Jon McCammond, [*The Exceptional Symmetry*](https://arxiv.org/pdf/1412.1855v1), arXiv:1412.1855v1 (2014), §3.
- arXiv:0710.5916v1 (2007), read; published as *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303.
