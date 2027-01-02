# Convergence of domino height pairings to the Gaussian free field

Let $U\subset\mathbb C$ be a bounded Jordan domain with smooth boundary and a marked boundary point $b$. For each sufficiently small lattice mesh $\varepsilon>0$, let $P_\varepsilon$ be a Temperleyan polyomino approximating $U$ in Kenyon's sense. Its boundary is within $O(\varepsilon)$ of $\partial U$, its counterclockwise lattice boundary follows locally the half-space of the nearby directed boundary tangent, and the removed root square lies within $O(\varepsilon)$ of $b$. A Temperleyan polyomino here is obtained from a polyomino whose corner squares have even lower-left coordinates in mesh units by removing one boundary-adjacent square of that same parity.

Give the domino tilings of $P_\varepsilon$ the uniform law. Let $h_\varepsilon$ be the [integer Thurston height](../thurston-dimer-height-function.md) on the lattice corner set $V_\varepsilon=P_\varepsilon\cap\varepsilon\mathbb Z^2$, with the same boundary normalization for every tiling: it takes four consecutive values around each square and has a height difference of magnitude $3$ across each edge crossed by a domino. For a real test function $\phi\in C_c^\infty(U)$, extended by zero outside $U$, put

$$
H_\varepsilon(\phi)=\varepsilon^2\sum_{x\in V_\varepsilon}\phi(x)\bigl(h_\varepsilon(x)-\mathbb E[h_\varepsilon(x)]\bigr).
$$

For every finite tuple $\phi_1,\ldots,\phi_r$ of such test functions, the vector of pairings converges in law as $\varepsilon\downarrow0$:

$$
\bigl(H_\varepsilon(\phi_j)\bigr)_{j=1}^r
\ \xrightarrow{\,\mathrm{law}\,}\
\frac{4}{\sqrt\pi}\bigl(\langle F,\phi_j\rangle\bigr)_{j=1}^r.
$$

Here $F$ is the continuum zero-boundary Gaussian free field with covariance kernel $K_U=(-\Delta_U)^{-1}$, with positive logarithmic singularity $(2\pi)^{-1}\log(1/|z-w|)$. In this convention the limiting covariance of the Gaussian vector is

$$
\frac{16}{\pi}\int_U\int_U \phi_i(z)K_U(z,w)\phi_j(w)\,dz\,dw.
$$

For the [logarithm-normalized field](../../gaussian-free-field/continuum-gaussian-free-field.md) $h$ with covariance kernel $G_U=2\pi K_U$, the limiting field in these pairings is $4h/(\pi\sqrt2)$. The centered height in the relative unit-step convention (the centered integer height divided by $4$) instead has limit $h/(\pi\sqrt2)$. The convergence here is of finite collections of pairings; no negative-Sobolev tightness assertion is included.

## Depends on

- [Thurston height function](../thurston-dimer-height-function.md)
- [Continuum zero-boundary Gaussian free field](../../gaussian-free-field/continuum-gaussian-free-field.md)
- [Planar Dirichlet inner product and Green's function](../../gaussian-free-field/continuum-dirichlet-inner-product-and-green-function.md)

## Proof depends on

- [Joint Gaussian moments of domino height eigenmode pairings](domino-height-eigenmode-moments.md)
- [Pairing formula for distinct-point domino height moments](distinct-point-height-moments.md)
- [Cramér–Wold device](../../../convergence-of-measures/cramer-wold-theorem/cramer-wold-device.md)

## Sources

- R. Kenyon, [*Dominos and the Gaussian free field*](https://doi.org/10.1214/aop/1015345599), Ann. Probab. 29 (2001), 1128–1137. In the [author version, arXiv:math-ph/0002027v1](https://arxiv.org/pdf/math-ph/0002027v1), see Theorem 1.1 (p. 1), the normalization of the field (p. 2, Eq. (1)), the approximants (§2.1, pp. 3–4), and the lattice area factor in the coefficient calculation (§3, p. 7).
- H. Cramér and H. Wold, [*Some Theorems on Distribution Functions*](https://doi.org/10.1112/jlms/s1-11.4.290), J. Lond. Math. Soc. 11 (1936), 290–294, for joint convergence from real linear projections.
