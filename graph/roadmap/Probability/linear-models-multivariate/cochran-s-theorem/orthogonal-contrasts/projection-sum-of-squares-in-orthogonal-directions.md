# Projection sum of squares in orthogonal directions

Let $1 \le q \le d$ be integers. In $\mathbb R^d$ with the Euclidean inner product, let $u_1,\ldots,u_q$ be nonzero vectors with $\langle u_k,u_l\rangle=0$ whenever $k\ne l$. Write $U=\operatorname{span}\{u_1,\ldots,u_q\}$ and let $P_U$ be the orthogonal projection onto $U$. For every $z\in\mathbb R^d$,

$$
\|P_U z\|^2 = \langle P_U z,z\rangle
= \sum_{k=1}^q \frac{\langle u_k,z\rangle^2}{\|u_k\|^2}.
$$

The vectors need not have unit length or span $\mathbb R^d$.

## Depends on

- [Inner product on a finite ℓ² product of inner product spaces](../../../../Analysis/hilbert-spaces/hilbert-direct-sum-finite.md)
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)
- [Finite-dimensional subspaces are complete](../../../../Topology/topological-modules/complete-of-finite-dimensional.md)
- [A complete subspace has an orthogonal projection](../../../../Analysis/hilbert-spaces/of-complete-space.md)

## Proof depends on

- [Nonzero pairwise orthogonal vectors are linearly independent](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/orthogonal-set-nonzero-linearly-independent.md)
- [The quadratic form of an orthogonal projection](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/quadratic-form-of-an-orthogonal-projection.md)
- [Orthogonal projection onto the line of a unit vector](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)
- [Sums of squares of orthogonal subspaces add](sums-of-squares-of-orthogonal-subspaces-add.md)

## Sources

- Dan Nettleton, *Statistics 510*, Iowa State University, 2019, [notes 9, *Orthogonal Linear Combinations, Contrasts, and Additional Partitioning of ANOVA Sums of Squares*, slides 3, 5–6](https://dnett.github.io/S510/09OrthogonalContrasts.pdf#page=5): the partition of the quadratic form, here in the identity-design case $X=I_d$ with response $z$ and rows $u_k^\top$ of the rank-$q$ matrix $C$. Only the matrix identity is used, not a distributional claim.
- Dan Nettleton, *Statistics 510*, Iowa State University, 2019, [notes 2, *Some Key Linear Models Results*, slides 5 and 9](https://dnett.github.io/S510/02KeyLMResults.pdf#page=5): notation for the projection matrix $P_U=C^\top(CC^\top)^{-1}C$ (design $C^\top$) and the least-squares estimate $\hat\beta=z$ for the identity design.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`Submodule.re_inner_starProjection_eq_normSq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L704): the first equality over the reals.
