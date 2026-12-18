# Polynomial evaluation on block lower triangular matrices

Let $R$ be a nonzero commutative ring with identity. For positive integers $r,m$, let $A$ be an $r\times r$ matrix, $B$ an $m\times m$ matrix, and $X$ an $m\times r$ matrix, all over $R$. Given $f(t)=\sum_{k=0}^{N}f_k t^k$ with $N\ge 0$, define $f(M)=\sum_{k=0}^{N}f_k M^k$ for any square matrix $M$, taking $M^0$ to be the identity of the same size. Then there is an $m\times r$ matrix $Y$ over $R$ such that

$$
f\!\left(\begin{pmatrix}A&0\\ X&B\end{pmatrix}\right)=\begin{pmatrix}f(A)&0\\ Y&f(B)\end{pmatrix},
$$

with both upper-right zero blocks of size $r\times m$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Vanni Noferini and Gerald Williams, "Matrices in companion rings, Smith forms, and the homology of 3-dimensional Brieskorn manifolds", Journal of Algebra 587 (2021), 1–19, doi:10.1016/j.jalgebra.2021.07.018; arXiv:1908.07331v2, Lemma 5.4, p. 11.
