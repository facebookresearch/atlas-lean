# Pointwise stabilizers in several dual-number directions

Let $R$ be a finite commutative ring with identity and fix a positive integer $k$. Write

$$
D_k=R[t_1,\ldots,t_k]/(t_jt_\ell:1\le j,\ell\le k).
$$

Write $\alpha_j$ for the class of $t_j$. Every element has the unique form $r_0+\sum_{j=1}^k r_j\alpha_j$, with coefficients in $R$; even the products of distinct $\alpha_j$ vanish. For $1\le i\le k$, put $D_{(i)}=R\oplus R\alpha_i\subseteq D_k$, the subring with just the $i$th direction. Both rings contain $R$ as the constants.

For either ring $A$, let $P(A)$ consist of the bijections $A\to A$ given by evaluation of a polynomial in $A[X]$. Its group operation is composition of functions; two polynomials defining the same function give just one element. Let $\operatorname{St}_A(R)$ consist of the members $F\in P(A)$ satisfying $F(r)=r$ for every $r\in R$.

For each $i$, restriction to $D_{(i)}$ gives an isomorphism of groups

$$
\operatorname{St}_{D_k}(R)\longrightarrow\operatorname{St}_{D_{(i)}}(R),\qquad F\longmapsto F|_{D_{(i)}}.
$$

Thus a polynomial permutation on the single direction that fixes every constant extends uniquely **as a function in the pointwise stabilizer** on $D_k$.

## Depends on

- Start with a finite [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) and form the [Quotient ring of a commutative ring by an ideal](../ideals-and-ideal-operations/quotient-ring.md) using all quadratic products of the variables, not just their squares.
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) supplies the polynomials over $A$ whose evaluations are tested for bijectivity.
- In the [Symmetric group: the group of permutations of a set](../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md), take the subgroup of polynomial permutations; applying [Stabilizer of a point under a group action](../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md) to every $r\in R$ and intersecting gives the pointwise stabilizer.
- [Isomorphism of groups](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md) concerns these groups under composition; the individual polynomial permutations are not required to be ring homomorphisms.

## Proof depends on

- [Polynomial functions in several dual-number directions](polynomial-functions-in-several-dual-number-directions.md), for the evaluation, the bijectivity test and the fixed constants on $D_k$ and, with $k=1$, on $D_{(i)}$

The proof in the source:

- Proposition 5.2 (v2, pp. 10–11) gives each constant-fixing polynomial permutation a representative $X+h(X)$ with $h\in R[X]$ vanishing everywhere on $R$.
- Proposition 5.5 (v2, pp. 11–12) identifies the two subgroups of permutations represented over $R$ by evaluating the same polynomial on $D_{(i)}$, so restriction is injective on the stabilizer.
- Corollary 4.2 (v2, p. 8) ensures that a representative over $R$ permuting one single-direction algebra also permutes $D_k$, since the single-direction algebras are isomorphic over $R$; the representative from Proposition 5.2 still fixes the constants.

## Sources

- Amr Ali Abdulkader Al-Maktry, [*Polynomial functions over dual numbers of several variables*](https://doi.org/10.1142/S0219498823502316), *Journal of Algebra and Its Applications* **22** (2023), no. 11, article 2350231. Locators for [arXiv:2002.01304v2](https://arxiv.org/abs/2002.01304v2): Definitions 2.1 and 2.3 and Remark 2.4, pp. 2–3; Corollary 4.2, p. 8; Definition 5.1, Proposition 5.2, Notation 5.4 and Proposition 5.5, pp. 10–12; Theorem 5.15 and its proof, p. 15.
- Mathlib, [`mem_fixingSubgroup_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/FixingSubgroup.lean#L111-L116), for membership in the subgroup fixing each element of a specified subset.
