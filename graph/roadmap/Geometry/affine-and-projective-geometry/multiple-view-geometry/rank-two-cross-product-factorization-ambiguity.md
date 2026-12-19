# Ambiguity of a rank-two cross-product factorization

**Lemma (Hartley–Zisserman, Lemma 9.11).** For a column vector $a\in\mathbb R^3$, let $[a]_\times$ be the matrix of the map $x\mapsto a\times x$. Suppose a real $3\times 3$ matrix $F$ of rank $2$ satisfies $F=[a]_\times A=[\tilde a]_\times\tilde A$ for vectors $a,\tilde a\in\mathbb R^3$ and real $3\times 3$ matrices $A,\tilde A$. Then there are a nonzero real scalar $k$ and a column vector $v\in\mathbb R^3$ such that

$$
\tilde a=ka,\qquad \tilde A=k^{-1}(A+av^T).
$$

**Proof.** Each vector is perpendicular to every column of $F$, since those columns are cross products with that vector. Neither vector is zero, since $F$ has rank $2$. The left null space of $F$ is one-dimensional, so $\tilde a=ka$ for some $k\ne 0$. Substituting gives $[a]_\times(k\tilde A-A)=0$. The kernel of $[a]_\times$ is the line spanned by $a$, so each column of $k\tilde A-A$ is a multiple of $a$. Taking these three coefficients as the entries of $v$ gives $k\tilde A-A=av^T$.

## Depends on

- [Rank of a matrix](../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [Cross product in three-dimensional Euclidean space](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross.md)

## Proof depends on

- [Orthogonality of the cross product to its first factor](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/inner-self-cross.md)
- [Rank–nullity theorem](../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md), applied to $F^T$.
- [Kernel of the cross-product map via the vector triple product](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross-cross-eq-smul-sub-smul.md): if $a\times x=0$ and $a\ne 0$, then $0=(a\times x)\times a=\|a\|^2 x-\langle x,a\rangle a$, so $x$ is a multiple of $a$.
- [A vector crossed with itself is zero](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross-self.md): by bilinearity, every multiple of $a$ lies in the kernel.

## Sources

- R. Hartley and A. Zisserman, *Multiple View Geometry in Computer Vision*, 2nd ed., Cambridge University Press, 2004, [doi:10.1017/CBO9780511811685](https://doi.org/10.1017/CBO9780511811685). [Chapter 9, authors’ copy](https://www.robots.ox.ac.uk/~vgg/hzbook/hzbook2/HZepipolar.pdf), Section 9.5.2, Lemma 9.11 and its proof, p. 255.
