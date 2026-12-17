# Asymptotics of Kenyon's inverse Kasteleyn coupling function on Temperleyan domains

Let $U\subset\mathbb C$ be a bounded smooth Jordan domain with marked root point $b\in\partial U$. For fixed $z\in U$, let $F_0^U(z,w)$ and $F_1^U(z,w)$ be the unique functions holomorphic in $w\in U\setminus\{z\}$, each with principal part $1/[\pi(w-z)]$ at $w=z$, continuous up to the boundary and zero at $w=b$. The boundary values of $F_0^U(z,\cdot)$ have real part zero; those of $F_1^U(z,\cdot)$ have imaginary part zero. Write $\mathcal P_{jk}a=\operatorname{Re}a$ if $j=k$ and $\mathcal P_{jk}a=i\operatorname{Im}a$ if $j\ne k$.

For the lattice limit, let $P_\varepsilon$ be [marked Temperleyan approximations](kenyon-temperleyan-polyomino-and-approximation.md) admitting domino tilings. Take the case where $\partial U$ is straight and horizontal or vertical in a fixed neighborhood of $b$ and the corresponding lattice boundary is straight with that orientation there, apart from the removed root square. Let $C_\varepsilon(v,w)$ be the coupling entry with white source $v\in W_j$ and black target $w\in B_k$ in the interior dual, in the [signed lattice gauge](kenyon-square-grid-kasteleyn-laplacian.md). Write $C_0$ for the unit-mesh whole-plane coupling function (the inverse-entry limit on squares of side $2n$ centered at the origin), and $C_{0,\varepsilon}(v,w)=C_0(0,(w-v)/\varepsilon)$ for its entry in mesh $\varepsilon$. Let $R_j^U(v,w)$ be the regular part $F_j^U(v,w)-1/[\pi(w-v)]$, extended to $w=v$ by removal of the pole.

For every fixed $\xi>0$, the whole-plane-subtracted estimate of Theorem 13 is

$$
\varepsilon^{-1}\bigl(C_\varepsilon(v,w)-C_{0,\varepsilon}(v,w)\bigr)
=\mathcal P_{jk}R_j^U(v,w)+o(1).
$$

The error tends to zero uniformly for lattice sites in the interior that are at least $\xi$ from the boundary of the lattice region. This estimate requires no fixed lower bound on $|w-v|$: it includes pairs approaching the same interior point. On compact subsets of the interior off-diagonal pair domain the theorem also gives the form without the whole-plane subtraction:

$$
\varepsilon^{-1}C_\varepsilon(v,w)=\mathcal P_{jk}F_j^U(v,w)+o(1).
$$

## Depends on


- [Temperleyan polyominos and the marked boundary approximation](kenyon-temperleyan-polyomino-and-approximation.md)
- [Discrete analyticity and boundary data of Kenyon’s coupling function](kenyon-discrete-coupling-boundary-data.md)
- [Fourier formula for the whole-plane domino coupling function](kenyon-whole-plane-domino-coupling-function.md)
- [The square-lattice Kasteleyn Laplacian on the black parity classes](kenyon-square-grid-kasteleyn-laplacian.md)

## Proof depends on


- [Discrete Dirichlet Green-function formula for Kenyon’s coupling function](kenyon-discrete-dirichlet-green-dipole.md)
- [Large-distance asymptotics of the whole-plane domino coupling function](kenyon-whole-plane-domino-coupling-asymptotics.md)
- [Planar Dirichlet inner product and Green's function](../gaussian-free-field/continuum-dirichlet-inner-product-and-green-function.md)
- [Local convergence of Kenyon’s discrete harmonic conjugate modulo constants](kenyon-local-conjugate-convergence.md)

## Expansion

State the scaled lattice Dirichlet Green-function difference limits of Lemma 17, including the whole-plane-subtracted comparison for pairs approaching the same interior point. Use a unit point source for the unaveraged positive lattice Laplacian. Keep the continuum Dirichlet normalization separate: for the operator $-(\partial_x^2+\partial_y^2)$, the Green function has logarithmic singularity $-(2\pi)^{-1}\log|w-z|$, while the analytic coupling kernel has principal part $1/[\pi(w-z)]$. Track the sign and factor of the source difference for each white parity. The local conjugate lemma controls differences relative to an interior reference site; justify how vanishing at the removed lattice root fixes the limiting additive constant and gives the continuum boundary normalization.

For the remaining smooth marked Jordan domains, state the shrinking-flat regime of §5.3 separately from the fixed-flat estimate: apart from the removed root square, the lattice boundary must be horizontal or vertical near the mark on a scale $\delta(\varepsilon)$ tending to zero sufficiently slowly. Use domains $U_\delta$ that agree with $U$ outside distance $2\delta$ of the mark and are flat within distance $\delta$. Specify the marked normalization of the maps $U_\delta\to U$, establish their convergence to the identity, and link the resulting kernel comparison via Proposition 15, Eqs. (7)–(8). This argument does not cover arbitrary Temperleyan discretizations.

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), §5.3, pp. 14–16, Theorem 13 (the regular correction and four parity projections, the off-diagonal simplification, and the fixed-flat and simply connected cases); the last paragraph of its proof, p. 16, and Proposition 15, pp. 17–18 (the shrinking-flat extension); Theorem 11, pp. 12–13 (the large-distance whole-plane term); Lemma 17, pp. 19–20 (the Green-function differences).
- R. Kenyon, [*Dominos and the Gaussian free field*](https://doi.org/10.1214/aop/1015345599), Ann. Probab. 29 (2001), 1128–1137, [author version, arXiv:math-ph/0002027v1](https://arxiv.org/pdf/math-ph/0002027v1), §2.2 for the normalized analytic Neumann Green-function formulation and §2.3, Eq. (4) and Proposition 2.2, pp. 4–5, for the use of the limiting kernels in the distinct-point height moments.
