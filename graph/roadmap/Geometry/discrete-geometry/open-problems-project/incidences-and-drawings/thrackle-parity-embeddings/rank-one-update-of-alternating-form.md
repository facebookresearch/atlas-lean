# Rank of an alternating form after a rank-one update over the field of two elements

Let $L$ be a finite-dimensional vector space over $\mathbb{F}_2$, let $B$ be an alternating bilinear form on $L$, and let $\ell:L\to\mathbb{F}_2$ be a linear functional. The form $B$ is allowed to be degenerate. Define the updated form by

$$
B'(x,y)=B(x,y)+\ell(x)\ell(y)\qquad(x,y\in L).
$$

Then $\operatorname{rank} B'$ is either $\operatorname{rank} B$ or $\operatorname{rank} B+1$. Rank here means the ordinary matrix rank of the form in a basis, not half that rank. This includes $\ell=0$ and the zero-dimensional space.

## Depends on

- [Rank of a bilinear form via its Gram matrix](../../../../../LinearAlgebra/bilinear-and-quadratic-forms/rank-of-a-bilinear-form/bilin-form-rank-eq-matrix-rank.md).

## Proof depends on

- [Linear Darboux theorem](../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/exists-is-symplectic-basis.md), for the nondegenerate alternating form on the quotient of $\ker\ell$ by the radical of its restricted form when $\ell\ne0$.

## Sources

- G. Cairns and Y. Nikolayevsky, [*Generalized Thrackle Drawings of Non-bipartite Graphs*](https://doi.org/10.1007/s00454-008-9095-5), *Discrete & Computational Geometry* 41 (2009), 119–134, §2, Remark 1 (rank convention), and §3, Lemma 3 and proof, pp. 124–125 (alternating block form and the two rank cases).
