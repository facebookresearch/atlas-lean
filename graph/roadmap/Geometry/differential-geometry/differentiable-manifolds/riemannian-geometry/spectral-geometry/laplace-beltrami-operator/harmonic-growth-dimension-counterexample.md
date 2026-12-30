# Failure of Euclidean harmonic-dimension comparison at an integer growth degree

This is the statement that, for some even integer $n\ge8$ and integer $k\ge2$, there is a smooth positive-definite metric $g$ on $\mathbb R^n$ which is Euclidean on a ball about $0$, is complete for its intrinsic distance $d_g$, has nonnegative Ricci curvature, has intrinsic open balls with $\mathrm{Vol}_g(B_g(0,R))/(\omega_n R^n)\to a$ for some $0<a<1$, where $\omega_n$ is the Euclidean unit ball volume, and carries $1+\binom{n+k-1}{k}+\binom{n+k-2}{k-1}$ linearly independent smooth real harmonic functions $u$ (using the metric trace of the covariant Hessian), each satisfying $|u(x)|\le C_u(1+d_g(0,x))^k$ for every $x$ and some $C_u\ge0$. Volume uses the usual Cartesian integral with density $\sqrt{\det g}$; distance is the infimum of lengths of $C^1$ paths. The integers in the selected statement are existential, not fixed to the values used in an illustrative construction.

Write $h_k(M)$ for the dimension of the space of harmonic functions on $M$ of polynomial growth of order at most $k$. Huang records that the conjecture that $h_k(M^n)\le h_k(\mathbb R^n)$ for every $k$ on $n$-manifolds with nonnegative Ricci curvature was refuted by Donnelly in 2001, and that the problem left open is the version for nonnegative sectional curvature (his Problem 1.2); this statement concerns the case of an integer growth degree $k$.

## Depends on

- [Laplace–Beltrami operator](laplacian.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md)
- [Ricci lower bound](../../curvature-of-riemannian-manifolds/ricci-ge.md)
- Cartesian Riemannian coefficients, intrinsic distance, Ricci curvature and Laplacian, and extended-volume ratio.

## Proof depends on

- Construct one complete metric with a positive subunit asymptotic volume ratio; realize enough independent global harmonic functions with exact degree, not degree plus an error.
- [Cross-section eigenvalue lower bound for harmonic growth dimension](harmonic-growth-dimension-lower-bound.md)

## Expansion


The [dimension count on a tangent cone](harmonic-growth-dimension-on-tangent-cone.md) includes modes at the growth cutoff. On the original manifold, the cross-section eigenvalue lower bound uses a strictly smaller cutoff; it does not show that modes at the cutoff give global functions with the same growth bound. The remaining work is to construct the complete metric on $\mathbb R^n$ specified in the statement, verify its local agreement with the Euclidean metric, nonnegative Ricci curvature, and positive subunit asymptotic volume ratio, relate its Cartesian formulas to the intrinsic ones, and prove the required count of independent global harmonic functions of growth at most the chosen integer degree.

## Sources

- X.-T. Huang, *Harmonic functions with polynomial growth on manifolds with nonnegative Ricci curvature*, arXiv:2109.07534 (2021), Section 1, the paragraph before Problem 1.2 and Problem 1.2, citing H. Donnelly, *Harmonic functions on manifolds of nonnegative Ricci curvature*, Internat. Math. Res. Notices 2001, 429–434.
- OpenAI Math, [`main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HarmonicGrowth.lean#L98-L99) (statement and local definitions).
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
