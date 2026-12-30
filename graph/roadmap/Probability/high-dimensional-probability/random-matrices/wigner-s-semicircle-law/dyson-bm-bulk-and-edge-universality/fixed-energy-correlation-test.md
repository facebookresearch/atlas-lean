# Fixed-energy tests of eigenvalue correlation measures

Let $A$ be a random real symmetric or complex Hermitian matrix of size $N\ge 1$.
Write $\lambda_1\le\cdots\le\lambda_N$ for its eigenvalues with multiplicity. For
$1\le k\le N$, let $P^{(k)}_{N,A}$ be the probability law of
$(\lambda_{i_1},\ldots,\lambda_{i_k})$ when the ordered tuple of distinct indices is
chosen uniformly, independently of $A$. The indices, not necessarily the eigenvalues,
are distinct.

At $-2<E<2$ write $\rho=\rho_{\mathrm{sc}}(E)=\sqrt{4-E^2}/(2\pi)$. For continuous
compactly supported $O:\mathbb R^k\to\mathbb R$, the fixed-energy test is

$$
T_N(A,E;O)=N^k\int_{\mathbb R^k}
O\bigl(N\rho(x_1-E),\ldots,N\rho(x_k-E)\bigr)\,dP^{(k)}_{N,A}(x).
$$

When $P^{(k)}_{N,A}$ has Lebesgue density $p^{(k)}_{N,A}$, the same test reads

$$
\int_{\mathbb R^k} O(\alpha)\,\rho^{-k}\,
p^{(k)}_{N,A}\!\left(E+\frac{\alpha_1}{N\rho},\ldots,E+\frac{\alpha_k}{N\rho}\right)
\,d\alpha.
$$

## Depends on

- [Increasing eigenvalues](../spectral-laws-and-dyson-bm/increasing-eigenvalues.md)
- [Semicircle density](../semicircle-pdfreal.md)

## Proof depends on

None.

## Expansion

Specify the uniform law on ordered injections and the coordinate map on the sampled
eigenvalues. The measure formulation includes discrete matrix entries and repeated eigenvalues.

## Sources

The measure convention and its density formula are derived here. The reference is for the bulk scaling.

- P. Bourgade, L. Erdős, H.-T. Yau and J. Yin, [*Fixed energy universality for generalized Wigner matrices*](https://doi.org/10.1002/cpa.21624), Comm. Pure Appl. Math. 69 (2016), no. 10, 1815–1881, Theorem 2.2 (not read; unverified).
