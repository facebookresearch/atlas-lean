# Harmonic growth dimension on a tangent cone at infinity

**Theorem (Huang, Proposition 3.3, equation (3.10)).** Let $C(X)$ be a tangent cone at infinity of a complete $n$-dimensional Riemannian manifold with $n\ge 2$, nonnegative Ricci curvature, and maximal volume growth: at a fixed basepoint, the volume of the intrinsic ball of radius $r$ divided by $r^n$ has a positive limit as $r\to\infty$. Write $o$ for the cone vertex and $d_C$ for the cone distance. Let $\Delta_X$ be the Laplacian on the measured cross-section $X$, and let $N_X(t)$ count the eigenvalues of $-\Delta_X$ that are at most $t$, with multiplicity and including the zero eigenvalue. For $k>0$, let $H_k(C(X))$ be the real vector space of weakly harmonic functions $u\in W^{1,2}_{\mathrm{loc}}(C(X))$, taken in their locally Lipschitz representatives, that satisfy $|u(y)|\le C(1+d_C(o,y))^k$ for all $y\in C(X)$ and some $C\ge 0$ depending on $u$. Then

$$
\dim H_k(C(X))=N_X\bigl(k(k+n-2)\bigr).
$$

To see why the cutoff includes equality, subtract $u(o)$ and expand the remaining function in cross-section eigenfunctions. At radius $r$, its squared norm in the fixed cross-section measure is the sum of $c_i^2r^{2\alpha_i}$, where $c_i$ is the coefficient of the mode with exponent $\alpha_i$ and eigenvalue $\lambda_i=\alpha_i(\alpha_i+n-2)$. The growth bound forces $c_i=0$ whenever $\alpha_i>k$. Conversely, every mode with $0<\alpha_i\le k$ is harmonic and meets the bound, including when $\alpha_i=k$. The modes are independent by orthogonality on the cross-section, and the constant mode accounts for the zero eigenvalue.

## Depends on

- [Laplace–Beltrami operator](laplacian.md)
- [Ricci lower bound](../../curvature-of-riemannian-manifolds/ricci-ge.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md)

## Proof depends on

- [Harmonic expansion on a tangent cone at infinity](harmonic-expansion-on-tangent-cone.md)

## Sources

- X.-T. Huang, *Harmonic functions with polynomial growth on manifolds with nonnegative Ricci curvature*, arXiv:2109.07534 (2021), Section 1, equation (1.6); Section 2, equations (2.1)–(2.4); Section 3, the paragraph before Theorem 3.1, equations (3.1) and (3.7), and Proposition 3.3, equation (3.10) and its proof.
