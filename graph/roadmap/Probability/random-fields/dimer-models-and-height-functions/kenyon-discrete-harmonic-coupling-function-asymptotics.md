# Asymptotics of Kenyon's inverse Kasteleyn coupling function on Temperleyan domains

Let $U\subset\mathbb C$ be a bounded smooth Jordan domain with marked root point $b\in\partial U$. For fixed $z\in U$, let $F_0^U(z,w)$ and $F_1^U(z,w)$ be the unique functions holomorphic in $w\in U\setminus\{z\}$, each with principal part $1/[\pi(w-z)]$ at $w=z$, continuous up to the boundary and zero at $w=b$. The boundary values of $F_0^U(z,\cdot)$ have real part zero; those of $F_1^U(z,\cdot)$ have imaginary part zero. Write $\mathcal P_{jk}a=\operatorname{Re}a$ if $j=k$ and $\mathcal P_{jk}a=i\operatorname{Im}a$ if $j\ne k$.

For the lattice limit, let $P_\varepsilon$ be [marked Temperleyan approximations](kenyon-temperleyan-polyomino-and-approximation.md) admitting domino tilings. Take the case where $\partial U$ is straight and horizontal or vertical in a fixed neighborhood of $b$ and the corresponding lattice boundary is straight with that orientation there, apart from the removed root square. Let $C_\varepsilon(v,w)$ be the coupling function with white source $v$ and black target $w$ in the interior dual graph, in the [signed lattice gauge](kenyon-square-grid-kasteleyn-laplacian.md). For $v\in W_j$, $w\in B_k$,

$$\varepsilon^{-1}C_\varepsilon(v,w)-\mathcal P_{jk}F_j^U(v,w)\longrightarrow 0$$

uniformly on compact subsets of the interior off-diagonal pair domain. More precisely, the whole-plane term in Theorem 13 is the entry $C_{0,\varepsilon}(v,w)$ of the [whole-plane kernel](kenyon-whole-plane-domino-coupling-function.md) with displacement measured in lattice units. Its regular correction on interior separated pairs is the corresponding projection of $F_j^U(v,w)-1/[\pi(w-v)]$ in $\varepsilon^{-1}(C_\varepsilon-C_{0,\varepsilon})$, with error $o(1)$.

## Depends on

- [Temperleyan polyominos and the marked boundary approximation](kenyon-temperleyan-polyomino-and-approximation.md)
- [Discrete analyticity and boundary data of Kenyon’s coupling function](kenyon-discrete-coupling-boundary-data.md)
- [Fourier formula and large-distance behavior of the whole-plane domino coupling function](kenyon-whole-plane-domino-coupling-function.md)

## Proof depends on

- [Discrete Dirichlet Green-function formula for Kenyon’s coupling function](kenyon-discrete-dirichlet-green-dipole.md)
- [Fourier formula and large-distance behavior of the whole-plane domino coupling function](kenyon-whole-plane-domino-coupling-function.md)
- [Planar Dirichlet inner product and Green's function](../gaussian-free-field/continuum-dirichlet-inner-product-and-green-function.md)

## Expansion

State the convergence of scaled lattice Dirichlet Green-function differences, and the corresponding local convergence and boundary normalization of their discrete harmonic conjugates. Track the Dirichlet Green-function normalization separately from the normalization of the analytic coupling kernel.

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), §5.3, pp. 14–16, Theorem 13 including the paragraph specifying the four parity projections and the fixed-flat and simply connected cases of its proof; Theorem 11, p. 12, for the whole-plane term; Lemma 17, pp. 19–20, for the Green-function differences.
- R. Kenyon, [*Dominos and the Gaussian free field*](https://doi.org/10.1214/aop/1015345599), Ann. Probab. 29 (2001), 1128–1137, [author version, arXiv:math-ph/0002027v1](https://arxiv.org/pdf/math-ph/0002027v1), §2.2 for the normalized analytic Neumann Green-function formulation and §2.3, Eq. (4) and Proposition 2.2, pp. 4–5, for the use of the limiting kernels in the distinct-point height moments.
