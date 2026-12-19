# Cross-section eigenvalue lower bound for harmonic growth dimension

**Theorem (as stated in Huang, Theorem 1.5).** Let $(M,g)$ be a complete noncompact $n$-dimensional Riemannian manifold with $n\ge 2$ and nonnegative Ricci curvature. Assume maximal volume growth: for a fixed basepoint $p\in M$, the limit of $\mathrm{Vol}_g(B_g(p,r))/r^n$ as $r\to\infty$ is positive, where $B_g(p,r)$ is the intrinsic ball. Assume that $M$ has a unique tangent cone at infinity, with measured cross-section $X$. Let $\Delta_X$ be the Laplacian on $X$, write $0=\lambda_0<\lambda_1\le\lambda_2\le\cdots$ for the eigenvalues of $-\Delta_X$ listed with multiplicity, and let $N_X(t)$ count those at most $t$, including $\lambda_0$.

For $k>0$, let $h_k(M)$ be the dimension of the real vector space of smooth harmonic functions $u$ on $M$ satisfying $|u(x)|\le C(1+d_g(p,x)^k)$ for all $x\in M$ and some $C\ge 0$ depending on $u$, where $d_g$ is the intrinsic distance. If $k(k+n-2)>\lambda_1$, then for every $0<\beta<k$,

$$
h_k(M)\ge N_X\bigl(\beta(\beta+n-2)\bigr).
$$

In the construction Huang describes around Theorem 1.5, the cone input is the individual homogeneous harmonic modes from cross-section eigenfunctions. These modes are transplanted to construct harmonic functions on increasingly large balls, with growth controlled by a three-circles estimate before passing to a global limit.

## Depends on

- [Laplace–Beltrami operator](laplacian.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md)
- [Ricci lower bound](../../curvature-of-riemannian-manifolds/ricci-ge.md)

## Proof depends on

- [Harmonic expansion on a tangent cone at infinity](harmonic-expansion-on-tangent-cone.md)

## Sources

- X.-T. Huang, *Harmonic functions with polynomial growth on manifolds with nonnegative Ricci curvature*, arXiv:2109.07534 (2021), Section 1, definition of $H_k(M)$, Theorem 1.5, equations (1.6)–(1.7), and the discussion of the construction before and after Theorem 1.5; Section 2, equations (2.1) and (2.3); Section 3, the paragraph immediately before Theorem 3.1 for the individual cone modes.
