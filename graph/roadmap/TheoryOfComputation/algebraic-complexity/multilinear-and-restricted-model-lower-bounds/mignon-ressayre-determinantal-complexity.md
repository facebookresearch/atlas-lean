# Mignon–Ressayre: quadratic lower bound on determinantal complexity

Mignon and Ressayre proved that expressing the n by n permanent as a determinant of affine forms requires matrices of size at least n²/2, using the curvature of the determinant hypersurface.

**Theorem (Mignon–Ressayre, 2004).** Let $F$ be a field of characteristic $0$. If $A$ is an $m \times m$ matrix whose entries are affine linear forms in the $n^2$ entries of an $n \times n$ matrix $X$ of variables such that $\mathrm{per}(X) = \det(A(X))$ as polynomials, then $m \ge n^2/2$.

## Expansion

For $n = 1$ the bound is trivial, so assume $n \ge 2$. Compare the Hessian matrices of second partial derivatives at a point where the polynomial vanishes but is smooth. At a generic zero of the permanent the Hessian has rank $n^2$, while at any zero of $\det_m$ the Hessian of $\det_m$ has rank at most $2m$. Composition with an affine map cannot increase the Hessian rank, so $n^2 \le 2m$; the main work is exhibiting a zero of $\mathrm{per}_n$ with full-rank Hessian.

Key unstated prerequisites needed before this node is ready for formalization:

- Determinantal complexity $\mathrm{dc}(f)$ and projections of the determinant.
- Hessian rank of the determinant at points of its zero set.

## Depends on

- [Determinantal complexity and the padded permanent orbit closure problem](../border-complexity-and-geometric-complexity-theory/det-vs-perm-gct.md)

## Proof depends on

- [Determinantal complexity and the padded permanent orbit closure problem](../border-complexity-and-geometric-complexity-theory/det-vs-perm-gct.md)

## Sources

- T. Mignon and N. Ressayre, "A quadratic bound for the determinant and permanent problem", International Mathematics Research Notices 2004(79), 4241–4253, [doi:10.1155/S1073792804142566](https://doi.org/10.1155/S1073792804142566) (main theorem, stated in the abstract and Section 1).
