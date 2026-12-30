# Lower bound for all nonzero eigenvalues of a neighborhood graph

Let $X\subset\mathbb R^D$ be a bounded connected open set with Lipschitz boundary, with $m=D$, or a compact connected smooth embedded submanifold without boundary, of dimension $m\ge1$. Let $\mu$ be a probability measure on $X$ whose density with respect to the $m$-dimensional volume lies between two positive constants, and let $X_1,\dots,X_n$ be independent with distribution $\mu$, $n\ge2$. Let $K:[0,\infty)\to[0,\infty)$ be nonincreasing with $K(1)>0$ and $K(t)=0$ for $t>1$.

For $r>0$ put $W_{ij}=K(|X_i-X_j|/r)$ and $D_W=\operatorname{diag}(\sum_jW_{ij})$, and let $0=\lambda_1\le\dots\le\lambda_n$ be the eigenvalues of $D_W-W$, with multiplicity.

There are positive constants $r_0\le1$, $c$, $c_1$ and $C_1$, which depend only on $X$, $\mu$ and $K$, such that for $0<r\le r_0$, with probability at least $1-C_1r^{-m}\exp(-c_1nr^m)$,

$$
\lambda_k\ge c\,\min\{n\,r^{m+2}k^{2/m},\ n\,r^m\}\qquad\text{for all }2\le k\le n .
$$

## Depends on

- [Weighted Laplacian of a multigraph](../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/laplacian.md)

## Proof depends on

- [Bi-Lipschitz cell grids on Lipschitz domains and closed manifolds](bi-lipschitz-cell-grids-on-domains-and-manifolds.md)
- [Every cell of a grid contains its expected number of sample points up to a constant factor](sample-counts-in-the-cells-of-a-grid.md)
- [Poincaré inequality for a weighted graph blown up from a box](poincare-inequality-for-a-graph-blown-up-from-a-box.md)
- [Laplacian quadratic form](../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/dot-product-mul-vec-laplacian.md)
- [Courant–Fischer max–min, upper-bound form](../../../../../Analysis/operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/exists-unit-le-of-submodule.md)

## Expansion

A good expansion separates two cases. For $k$ larger than the number $A$ of charts, cover the sample by at most $k-1$ boxes of cells and use the functions with mean zero on each box. For $2\le k\le A$, bound $\lambda_2$ by linking the means over overlapping charts, which uses that $X$ is connected.

## Sources

- A. Green, S. Balakrishnan and R. J. Tibshirani, [*Minimax Optimal Regression over Sobolev Spaces via Laplacian Regularization on Neighborhood Graphs*](https://proceedings.mlr.press/v130/green21a/green21a.pdf#page=4), AISTATS 2021, PMLR 130, 2602–2610, main PDF pp. 4–5, (7), (P1)–(P2), (K1), and p. 9, (P3)–(P4), for the setting only.

The bound in this form and its proof, which compares no continuum eigenvalues, are derived here.
