# Block triangular form of the companion matrix of a product

Let $R$ be an elementary divisor domain: a commutative integral domain in which every finite matrix can be made diagonal by invertible left and right multipliers, with each diagonal entry dividing the next. Let $a,b\in R[t]$ be monic of degrees $m,r\ge 1$, respectively, and set $g=ab$ and $n=m+r$. Write $a(t)=t^m+\sum_{k=0}^{m-1}a_k t^k$. Define the upper triangular $n\times n$ matrix $U$ by $U_{ii}=1$, $U_{ij}=a_{m-(j-i)}$ when $1\le j-i\le m$, and $U_{ij}=0$ otherwise off the diagonal, for $1\le i,j\le n$. Let $L_m$ be the $m\times m$ matrix with ones on the antidiagonal and zeros elsewhere, and let $E$ be the $m\times r$ matrix whose only nonzero entry is a $1$ at $(1,r)$. For the companion matrices of $g$, $a$, and $b$, one has

$$
U C_g U^{-1}=\begin{pmatrix}C_b&0\\ E&L_m C_a^{\mathsf T}L_m\end{pmatrix},
$$

where the superscript $\mathsf T$ denotes transpose and the upper-right zero block has size $r\times m$.

## Depends on

- [Companion matrix of a monic polynomial](monic-polynomial-companion-matrix.md)
- [Smith normal form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/smith-normal-form.md)

## Proof depends on

None.

## Sources

- Vanni Noferini and Gerald Williams, "Matrices in companion rings, Smith forms, and the homology of 3-dimensional Brieskorn manifolds", Journal of Algebra 587 (2021), 1–19, doi:10.1016/j.jalgebra.2021.07.018; arXiv:1908.07331v2, Lemma 5.1 and its proof, pp. 9–10.
