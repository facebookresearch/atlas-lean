# Kenyon’s off-diagonal coupling limit with a source at a flat horizontal boundary

Use the [marked Temperleyan coupling-function setting](kenyon-discrete-harmonic-coupling-function-asymptotics.md). Let $x$ be a boundary point distinct from the root mark, where $\partial U$ and the corresponding boundary of $P_\varepsilon$ have straight horizontal segments in a fixed neighborhood. Let $v^\varepsilon\in W_j$ approach $x$ within $O(\varepsilon)$ and let $w^\varepsilon\in B_k$ approach an interior point $w\in U$. In Kenyon’s signed gauge the off-diagonal limits at such a flat boundary are

$$\lim_{\varepsilon\downarrow0}\varepsilon^{-1}C_\varepsilon(v^\varepsilon,w^\varepsilon)=\begin{cases}
0,&j=0,\\
\mathcal P_{1k}F_1^U(x,w),&j=1.
\end{cases}$$

Here $F_1^U(x,w)$ is the boundary value in the first variable of the continuum kernel for the same marked domain, and $\mathcal P_{1k}$ is its black-target parity projection.

## Depends on

- [Asymptotics of Kenyon's inverse Kasteleyn coupling function on Temperleyan domains](kenyon-discrete-harmonic-coupling-function-asymptotics.md)

## Proof depends on


- [Large-distance asymptotics of the whole-plane domino coupling function](kenyon-whole-plane-domino-coupling-asymptotics.md)
- [Reflection formula for Kenyon’s signed half-plane coupling kernel](kenyon-half-plane-coupling-reflection.md)
- [Odd reflection of the discrete Dirichlet Green function on a doubled graph](kenyon-flat-dirichlet-green-reflection.md)

## Expansion

Establish the finite-domain Green-function estimates for a white source within $O(\varepsilon)$ of the flat horizontal boundary and a target tending to an interior point. Quantify how the source and its dipole endpoints sit relative to the discrete Dirichlet row. Show cancellation after scaling for the horizontal dipole associated with $W_0$, and identify the scaled normal-dipole contribution associated with $W_1$, including the regular correction to the half-plane term with boundary pole $2/(\pi(w-x))$. Control the exposed-square terms that enforce a single-valued conjugate when the domain has holes.

## Sources


- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), §5.2, Eqs. (4)–(5), pp. 13–14; §5.3, Theorem 14 and the off-diagonal statement immediately after its proof, p. 17. The parity projection is the convention immediately after Theorem 13, p. 15.
- R. Kenyon, "Conformal invariance of domino tiling", Ann. Probab. 28 (2000), 759–795, doi:10.1214/aop/1019160260, arXiv:math-ph/9910002v1, Section 5.3, proof of Corollary 19, p. 20 of the author version.

