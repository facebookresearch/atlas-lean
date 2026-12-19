# Harmonic expansion on a tangent cone at infinity

**Theorem (Huang, Theorem 3.1).** Let $C(X)$ be a tangent cone at infinity of a complete $n$-dimensional Riemannian manifold with $n\ge 2$, nonnegative Ricci curvature, and maximal volume growth: at a fixed basepoint, the volume of the intrinsic ball of radius $r$ divided by $r^n$ has a positive limit as $r\to\infty$. Write $o$ for the cone vertex and $(x,r)$ for a point with $x\in X$ and $r>0$ its distance from $o$. Write $\Delta_X$ for the Laplacian on the measured cross-section $X$. Let $(\varphi_i)_{i\ge 0}$ be Lipschitz representatives of a real orthonormal eigenbasis for $-\Delta_X$ with respect to the cross-section measure, with eigenvalues $0=\lambda_0<\lambda_1\le\lambda_2\le\cdots$ listed with multiplicity. For $i\ge 1$, let $\alpha_i>0$ satisfy $\alpha_i(\alpha_i+n-2)=\lambda_i$.

For $R>0$, let $B_R(o)$ be the open cone ball of radius $R$. Every $u\in W^{1,2}_{\mathrm{loc}}(B_R(o))$ with vanishing weak Laplacian, taken in its locally Lipschitz representative and satisfying $u(o)=0$, has an expansion with real coefficients $c_i$ for $0<r<R$:

$$
u(x,r)=\sum_{i=1}^{\infty}c_i r^{\alpha_i}\varphi_i(x).
$$

The series converges locally uniformly and in $W^{1,2}_{\mathrm{loc}}(B_R(o))$. The individual modes $r^{\alpha_i}\varphi_i(x)$ are weakly harmonic on the cone, as stated immediately before Theorem 3.1.

## Depends on

- [Laplace–Beltrami operator](laplacian.md)
- [Ricci lower bound](../../curvature-of-riemannian-manifolds/ricci-ge.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md)

## Sources

- X.-T. Huang, *Harmonic functions with polynomial growth on manifolds with nonnegative Ricci curvature*, arXiv:2109.07534 (2021), Section 2, equations (2.1)–(2.4); Section 3, the paragraph immediately before Theorem 3.1 and Theorem 3.1, equation (3.1).
