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
- [Transpositions](../../../../AlgebraicGeometry/algebraic-curves/moduli-of-curves/hurwitz-and-topological-recursion/jucys-murphy-elements-and-specht-modules/transpositions.md)
- [Full cycle type of a permutation of a finite set, fixed points included](../../../permutation-groups/symmetric-groups/permutation-cycle-type.md)
- [Two permutations of a finite set are conjugate if and only if they have the same cycle type](../../../permutation-groups/symmetric-groups/conjugate-permutations-have-same-cycle-type.md)
- [The triangle-division action gives an outer isomorphism](outer-isomorphism-from-triangle-divisions.md)
- [The action on opposite icosahedral pairs gives an outer automorphism](outer-automorphism-from-icosahedral-pairs.md)
- [Transposition](../../../permutation-groups/symmetric-groups/cycles-and-transpositions/transposition.md)

## Proof depends on

- [Two permutations of a finite set are conjugate if and only if they have the same cycle type](../../../permutation-groups/symmetric-groups/conjugate-permutations-have-same-cycle-type.md)
- Howard–Millson–Snowden–Vakil, §1.1, the transposition image in the mystic-pentagon action and the image of the displayed product of three disjoint transpositions under the coset isomorphism $f$.
- Howard–Millson–Snowden–Vakil, §1.2, the triangle-action transposition image and the statement that this isomorphism is inverse to $f$.
- Howard–Millson–Snowden–Vakil, §1.3, the identification with the action on opposite icosahedral pairs.

## Expansion

Attach the class sizes $|T_X|=|U_Y|=15$, or the correspondence of conjugacy classes under the isomorphism $\rho_Y$, used to pass from the image of one transposition to $\rho_Y(T_X)=U_Y$. For $Y=\mathcal P$, this page also rests on the open identification named on [The action on opposite icosahedral pairs gives an outer automorphism](outer-automorphism-from-icosahedral-pairs.md).

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of S₆, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303; §§1.1–1.3.
