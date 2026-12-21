# Kenyon's conformal invariance theorem for planar domino tilings

On Temperleyan approximations of a bounded smooth Jordan domain $U \subset \mathbb{C}$, the mixed centered height moments at distinct interior points converge to finite conformally invariant limits, the limiting mean height is harmonic with tangent-angle boundary values, and boundary-monomer ratios are conformally covariant.

Let $U \subset \mathbb{C}$ be a bounded Jordan domain with smooth boundary, and let $P_\varepsilon \subset \varepsilon\mathbb{Z}^2$ ($\varepsilon \downarrow 0$) be Temperleyan polyominos approximating $U$ (each obtained by removing a boundary corner vertex $x_0^\varepsilon \to x_0 \in \partial U$) with uniform domino tiling measure $\mu_\varepsilon$ and Thurston integer height function $h_\varepsilon : V^*(P_\varepsilon) \to \mathbb{Z}$, with mean $\bar{h}_\varepsilon(x) := \mathbb{E}[h_\varepsilon(x)]$.

1. **Conformally invariant mixed height moments at distinct points:** For every integer $k \ge 2$ and every $k$-tuple of pairwise distinct interior points $z_1, \dots, z_k \in U$ approximated by lattice corners $z_1^\varepsilon, \dots, z_k^\varepsilon \in V^*(P_\varepsilon)$, the mixed centered moment

$$
\mathbb{E}\!\left[\prod_{j=1}^k \bigl(h_\varepsilon(z_j^\varepsilon) - \bar{h}_\varepsilon(z_j^\varepsilon)\bigr)\right]
$$

converges as $\varepsilon \downarrow 0$ to a finite limit that is conformally invariant: for any conformal bijection $\psi : \tilde{U} \to U$, the limiting mixed moment at $(\psi(w_1), \dots, \psi(w_k))$ in $U$ equals that at $(w_1, \dots, w_k)$ in $\tilde{U}$. (By contrast, the single-point variance $\operatorname{Var}(h_\varepsilon(z^\varepsilon))$ diverges logarithmically as $\frac{8}{\pi^2}\log(1/\varepsilon)$.)

2. **Limiting mean height profile:** As $\varepsilon \downarrow 0$, $\bar{h}_\varepsilon$ converges uniformly on compact subsets of $U$ to the unique harmonic function $\bar{h}$ on $U$ whose boundary values on $\partial U$ equal $\frac{2}{\pi}$ times the counterclockwise turning angle of the boundary tangent measured from the removed Temperleyan corner basepoint $x_0 \in \partial U$.

3. **Boundary-monomer correlation ratios:** For two distinct smooth boundary points $x, y \in \partial U$ approximated by boundary vertices $x_\varepsilon \in W$ and $y_\varepsilon \in B$ of $P_\varepsilon$, the rescaled partition-function ratio $Z(P_\varepsilon \setminus \{x_\varepsilon, y_\varepsilon\}) / Z(P_\varepsilon)$ for removing the pair of boundary vertices (two boundary monomers) transforms covariantly with the boundary Poisson kernel, yielding conformally invariant cross-ratios for four marked boundary points.

## Expansion

Break this conformal-invariance theorem into intermediate results:

1. **Contour integral representation of mixed height moments:** Express the mixed centered moment $\mathbb{E}[\prod_{j=1}^k (h_\varepsilon(z_j^\varepsilon) - \bar{h}_\varepsilon(z_j^\varepsilon))]$ for pairwise distinct $z_1, \dots, z_k$ as a $k$-fold sum over disjoint lattice paths from $\partial P_\varepsilon$ to $z_j^\varepsilon$ of determinantal edge correlations via Kenyon's local-statistics theorem.
2. **Passage from discrete sums to continuum contour integrals:** Use the off-diagonal asymptotics of $C_\varepsilon = K_\varepsilon^{-1}$ on disjoint paths to prove convergence of the $k$-fold lattice sums to finite $k$-fold contour integrals of the limiting kernels $F_0, F_1$.
3. **Vanishing of higher cyclic contractions ($k \ge 3$):** Show that cyclic determinant terms of length $m \ge 3$ cancel upon summing over the four sublattice orientations, leaving only pairwise (Wick) contractions expressed via the continuum Dirichlet Green's function $G_U(z_i, z_j)$.
4. **Harmonicity of the limiting mean height:** Compute the first-order boundary-angle contribution to $\mathbb{E}[h_\varepsilon(z^\varepsilon)]$ via the single-edge coupling kernel and identify its limit with the harmonic extension of the boundary turning angle.

## Depends on

- [Asymptotics of Kenyon's inverse Kasteleyn coupling function on Temperleyan domains](kenyon-discrete-harmonic-coupling-function-asymptotics.md)
- [Thurston height function of a planar bipartite dimer configuration](thurston-dimer-height-function.md)
- [Conformal invariance of the planar Dirichlet inner product and Green's function](../gaussian-free-field/conformal-invariance-of-dirichlet-inner-product-and-green-function.md)

## Proof depends on

- [Asymptotics of Kenyon's inverse Kasteleyn coupling function on Temperleyan domains](kenyon-discrete-harmonic-coupling-function-asymptotics.md)
- [Kenyon's determinantal local-statistics theorem for planar bipartite dimers](kenyon-local-statistics-and-inverse-kasteleyn-formula.md)
- [Thurston height function of a planar bipartite dimer configuration](thurston-dimer-height-function.md)
- [Conformal invariance of the planar Dirichlet inner product and Green's function](../gaussian-free-field/conformal-invariance-of-dirichlet-inner-product-and-green-function.md)
- [Kenyon’s off-diagonal coupling limit with a source at a flat horizontal boundary](kenyon-flat-boundary-coupling-limit.md)
- [Conformal covariance of Kenyon’s limiting coupling kernels](kenyon-coupling-kernel-conformal-covariance.md)

## Sources

- R. Kenyon, *Conformal invariance of domino tiling*, Ann. Probab. 28 (2000), 759–795, [Project Euclid](https://doi.org/10.1214/aop/1019160260), Theorem 1, Section 1, and Section 6.
- R. Kenyon, *Dominos and the Gaussian free field*, Ann. Probab. 29 (2001), 1128–1137, [Project Euclid](https://doi.org/10.1214/aop/1015345599), Section 1, Remark 1.
