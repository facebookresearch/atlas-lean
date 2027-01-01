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

- For $v\in W_0$, require both dipole sites $v\pm\varepsilon$ to lie in the interior of the Dirichlet graph $B'_0(P_\varepsilon)$. For $w\in B_0$ in the interior dual, prove $\operatorname{Re}C_\varepsilon(v,w)=G(v+\varepsilon,w)-G(v-\varepsilon,w)$ with zero boundary data and $\Delta_w G(a,w)=\delta_a(w)$ ([Discrete Dirichlet Green-function formula for Kenyon’s coupling function](kenyon-discrete-dirichlet-green-dipole.md)).
- On the whole-plane black lattice corresponding to $B_0$, with mesh $2\varepsilon$, prove that for $|w-v|/\varepsilon\to\infty$ the rescaled horizontal dipole of $G_0$ equals $\operatorname{Re}(1/[\pi(w-v)])+O(\varepsilon/|w-v|^2)$ (Kenyon, proof of Lemma 17, p. 19).
- For $v\in W_0$ and $w\in B_0$ approaching distinct interior points $z_1,z_2$ to within $O(\varepsilon)$, prove that $\varepsilon^{-1}(G(v+\varepsilon,w)-G(v-\varepsilon,w))$ converges to $2\partial_{x_1}g_U(z_1,z_2)$, where $x_1=\operatorname{Re}z_1$ and the continuum Dirichlet Green function uses $\Delta=-\partial_x^2-\partial_y^2$ (Kenyon, Lemma 17, pp. 19–20).
- Identify the **real part** $2\partial_{x_1}g_U(z_1,z_2)=\operatorname{Re} F_0^U(z_1,z_2)$ off the diagonal. Recover the imaginary part from the discrete conjugate on $B_1$, fixing its additive constant by the root normalization. Prove local convergence off the pole for the two components separately. Their combination, not either parity alone, gives the analytic kernel. Treat $W_1$ with the projections $\mathcal P_{1k}$ (compare Kenyon, proof of Theorem 13, p. 16, and Corollary 18, p. 20).
- For sites in a compact interior region with $|w-v|=o(1)$, subtract the whole-plane dipole before taking the limit. Control the regular correction on $B_0$ and its conjugate on $B_1$ at scale $\varepsilon$, as required by the whole-plane-subtracted estimate above (Kenyon, proof of Theorem 13, p. 16, and proof of Lemma 17, pp. 19–20).
- Prove that when $v$ and $w$ stay a fixed distance apart, $\varepsilon^{-1} C_{0,\varepsilon}(v, w) = \mathcal P_{jk} \frac{1}{\pi (w - v)} + o(1)$ for $v \in W_j$, $w \in B_k$ (stated without proof in Kenyon, 1999, arXiv:math-ph/9910002v1, remark after Theorem 13, p. 15).

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), §5.3, pp. 14–16, Theorem 13 (the regular correction and four parity projections, the off-diagonal simplification, and the fixed-flat and simply connected cases); the last paragraph of its proof, p. 16, and Proposition 15, pp. 17–18 (the shrinking-flat extension); Theorem 11, pp. 12–13 (the large-distance whole-plane term); Lemma 17, pp. 19–20 (the Green-function differences).
- R. Kenyon, [*Dominos and the Gaussian free field*](https://doi.org/10.1214/aop/1015345599), Ann. Probab. 29 (2001), 1128–1137, [author version, arXiv:math-ph/0002027v1](https://arxiv.org/pdf/math-ph/0002027v1), §2.2 for the normalized analytic Neumann Green-function formulation and §2.3, Eq. (4) and Proposition 2.2, pp. 4–5, for the use of the limiting kernels in the distinct-point height moments.
- arXiv:math-ph/9910002v1 (1999), read; published as R. Kenyon, *Annals of Probability* 28(2):759–795, 2000. The step locators follow this version.
