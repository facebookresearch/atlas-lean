# Convex functions at the weights of a sum of rank-one matrices

Let $n\ge0$ be an integer and $J$ a finite set, let $v_j\in\mathbb C^n$ for $j\in J$ be vectors with real weights $m_j\ge0$, and put $P=\sum_{j\in J}m_jv_jv_j^*$, a positive semidefinite Hermitian $n\times n$ matrix with the eigenvalues $p_1,\dots,p_n$, listed with multiplicity. Then for every convex function $\varphi:\mathbb R\to\mathbb R$ with $\varphi(0)=0$,

$$
\sum_{j\in J}\varphi\bigl(m_j\|v_j\|^2\bigr)\le\sum_{i=1}^n\varphi(p_i),
$$

where $\|v_j\|$ is the Euclidean norm. The vectors need not be orthogonal, and $J$ may have more than $n$ elements.

## Depends on

- [Spectral theorem for Hermitian matrices](../../eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md), for the eigenvalues listed with multiplicity

## Proof depends on

- [Peierls' inequality](../../../Analysis/operator-theory/eigenvalue-inequalities/peierls-and-klein-inequalities/peierls-inequality.md)
- [Geometric multiplicities of matrix products AB and BA agree](../../eigenvalues-and-canonical-forms/eigenvalues-of-the-products-ab-and-ba/nonzero-eigenvalues-of-ab-and-ba/finrank-eigenspace-mul-eq-3.md)

## Expansion

A good expansion applies Peierls' inequality to the Gram matrix of the vectors $\sqrt{m_j}\,v_j$, whose diagonal entries are the numbers $m_j\|v_j\|^2$ and whose nonzero eigenvalues are those of $P$.

## Sources

- E. A. Carlen, Trace inequalities and quantum entropy: an introductory course, lecture-notes draft of May 3, 2009 (published in Contemp. Math. 529, 2010), Theorem 2.9 in the numbering of that draft, for Peierls' inequality only.

The statement and its proof are derived here.
