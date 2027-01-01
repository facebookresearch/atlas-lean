# Transposition images in the six-object actions

Let $X=\{1,2,3,4,5,6\}$. Let $\mathcal C$ be the set of admissible triangle divisions on $X$, and let $\mathcal P$ be the set of opposite pairs of antipodally labeled icosahedra with labels $X$. For either choice $Y\in\{\mathcal C,\mathcal P\}$, let $\rho_Y:\operatorname{Sym}(X)\to\operatorname{Sym}(Y)$ be the relabeling isomorphism for that action.

Let $T_X$ be the set of transpositions in $\operatorname{Sym}(X)$, and let $U_Y$ be the set of products of three disjoint transpositions in $\operatorname{Sym}(Y)$. Then

$$
\rho_Y(T_X)=U_Y,\qquad \rho_Y^{-1}(U_Y)=T_X.
$$

## Depends on

- [Admissible triangle divisions](admissible-triangle-divisions.md)
- [Antipodally labeled icosahedra](antipodally-labeled-icosahedra.md)
- [Opposite antipodally labeled icosahedra](opposite-antipodally-labeled-icosahedra.md)
- [Symmetric group: the group of permutations of a set](../symmetric-group.md)
- [Transposition](../../../permutation-groups/symmetric-groups/cycles-and-transpositions/transposition.md)
- [The triangle-division action gives an outer isomorphism](outer-isomorphism-from-triangle-divisions.md)
- [The action on opposite icosahedral pairs gives an outer automorphism](outer-automorphism-from-icosahedral-pairs.md)

## Proof depends on

- [There are six admissible triangle divisions](six-admissible-triangle-divisions.md)
- [The twelve antipodally labeled icosahedra form six opposite pairs](six-opposite-icosahedral-pairs.md)
- [There are fifteen triple transpositions on six letters](triple-transpositions-on-six-letters.md)
- [Swapping labels 1 and 2 on triangle divisions](swapping-labels-1-and-2-on-triangle-divisions.md)
- [Swapping labels 1 and 2 on opposite icosahedral pairs](swapping-labels-1-and-2-on-opposite-icosahedral-pairs.md)
- [Two permutations of a finite set are conjugate if and only if they have the same cycle type](../../../permutation-groups/symmetric-groups/conjugate-permutations-have-same-cycle-type.md)
- [Number of transpositions in the symmetric group](../../../../Probability/random-walks/recurrence-and-walks-on-graphs-and-groups/random-walks-on-finite-groups/two-mul-card-is-swap.md)

## Proof

In either action, the image of $(12)$ is a product of three disjoint transpositions. Every member of $T_X$ is conjugate to $(12)$. The homomorphism $\rho_Y$ carries conjugates of $(12)$ to conjugates of its image, and conjugation preserves cycle type. Thus $\rho_Y(T_X)\subseteq U_Y$.

Each choice of $Y$ has exactly six elements, so $U_Y$ has $15$ elements by the count of triple transpositions on a six-element set. There are also $\binom{6}{2}=15$ transpositions on $X$. Injectivity of $\rho_Y$ makes the inclusion an equality and gives the inverse-image equality.

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of S₆, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303; linked arXiv version, §§1.2–1.3, pp. 2–3 (the two actions), and §2.4, p. 7 (exchange of pairs and synthemes).
