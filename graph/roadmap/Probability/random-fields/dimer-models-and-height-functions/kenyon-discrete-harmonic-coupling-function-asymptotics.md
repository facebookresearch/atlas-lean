# Asymptotics of Kenyon's inverse Kasteleyn coupling function on Temperleyan domains

On Temperleyan approximations $P_\varepsilon \subset \varepsilon\mathbb{Z}^2$ of a bounded Jordan domain $U \subset \mathbb{C}$, Kenyon's rescaled inverse Kasteleyn coupling function converges away from the diagonal to an explicit linear combination of analytic functions with simple pole $(\pi(z_2 - z_1))^{-1}$ and boundary values determined by $\partial U$.

Let $U \subset \mathbb{C}$ be a bounded Jordan domain with smooth boundary, and for $\varepsilon \downarrow 0$ let $P_\varepsilon \subset \varepsilon\mathbb{Z}^2$ be a Temperleyan polyomino approximating $U$ (with its four parity sublattices $W_0, W_1, B_0, B_1$ indexed by coordinates modulo $2\varepsilon$ and a single boundary corner removed so that $|W| = |B|$). Equip $P_\varepsilon$ with Kenyon's complex Kasteleyn matrix $K_\varepsilon$ (horizontal weights $1$, vertical weights $i$, or the gauge-equivalent four-sublattice weighting of Kenyon 2000) and denote its inverse by $C_\varepsilon = K_\varepsilon^{-1}$.

Then $C_\varepsilon(v_1, \cdot)$ is discrete analytic away from $v_1$ and, as $\varepsilon \downarrow 0$, for every pair of distinct points $z_1, z_2 \in U$ approximated by $v_1^\varepsilon \to z_1$ ($v_1^\varepsilon \in W_0$ or $W_1$) and $v_2^\varepsilon \to z_2$ ($v_2^\varepsilon \in B_0$ or $B_1$), the rescaled coupling function $\varepsilon^{-1} C_\varepsilon(v_1^\varepsilon, v_2^\varepsilon)$ converges uniformly on compact subsets of $(U \times U) \setminus \{(z, z) : z \in U\}$ to the real or imaginary parts of two canonical analytic functions $F_0(z_1, z_2)$ and $F_1(z_1, z_2)$ on $U \setminus \{z_1\}$. These limiting kernels are uniquely characterized by having a simple pole of residue $1/\pi$ at $z_2 = z_1$ (specifically $F_0(z_1, z_2) = \frac{1}{\pi(z_2 - z_1)} + O(1)$ and $F_1(z_1, z_2) = \frac{1}{\pi(z_2 - z_1)} + O(1)$, matching the whole-plane asymptotic $\operatorname{Re} C_0(0, w) = \frac{1}{\pi}\operatorname{Re}\frac{1}{w} + O(|w|^{-2})$ on $B_0$) together with Dirichlet/Neumann boundary conditions on $\partial U$ determined by the boundary tangent direction.

## Expansion

Break this coupling-function scaling limit into intermediate results:

1. **Four-sublattice decoupling of $K_\varepsilon$:** Show that $K_\varepsilon^* K_\varepsilon$ decouples into discrete Laplacians on the four parity sublattices $W_0, W_1, B_0, B_1$, with Dirichlet boundary conditions on two sublattices and Neumann boundary conditions on the other two along horizontal and vertical boundary segments of $P_\varepsilon$.
2. **Whole-plane inverse Kasteleyn kernel:** Establish the exact Fourier integral for $C_0$ on $\mathbb{Z}^2$ and derive the asymptotic expansion $C_0(0, w) = \frac{1}{\pi}\operatorname{Re}(1/w) + O(|w|^{-2})$ for $w \in B_0(\mathbb{Z}^2)$ and $\frac{i}{\pi}\operatorname{Im}(1/w) + O(|w|^{-2})$ for $w \in B_1(\mathbb{Z}^2)$ (Kenyon 2000, Theorem 11).
3. **Harmonic correction and boundary convergence:** Express $C_\varepsilon - C_0$ in terms of discrete Dirichlet and Neumann harmonic extensions on $P_\varepsilon$ and pass to the continuum limit via discrete Beurling and Harnack estimates.
4. **Conformal covariance of the limiting kernel:** Verify that $F_0(z_1, z_2)$ and $F_1(z_1, z_2)$ transform covariantly under conformal bijections of $U$.

## Depends on

- [Kenyon's determinantal local-statistics theorem for planar bipartite dimers](kenyon-local-statistics-and-inverse-kasteleyn-formula.md)
- [Harmonicity and uniform regularity of discrete holomorphic functions on isoradial graphs](../../percolation/discrete-complex-analysis-and-planar-ising/discrete-holomorphic-harmonicity-and-beurling-regularity.md)
- [Planar Dirichlet inner product and Green's function](../gaussian-free-field/continuum-dirichlet-inner-product-and-green-function.md)

## Proof depends on

- [Kenyon's determinantal local-statistics theorem for planar bipartite dimers](kenyon-local-statistics-and-inverse-kasteleyn-formula.md)
- [Temperley's bijection between planar dimer coverings and spanning trees](temperley-bijection-between-dimers-and-spanning-trees.md)
- [Harmonicity and uniform regularity of discrete holomorphic functions on isoradial graphs](../../percolation/discrete-complex-analysis-and-planar-ising/discrete-holomorphic-harmonicity-and-beurling-regularity.md)
- [Planar Dirichlet inner product and Green's function](../gaussian-free-field/continuum-dirichlet-inner-product-and-green-function.md)

## Sources

- R. Kenyon, *Conformal invariance of domino tiling*, Ann. Probab. 28 (2000), 759–795, [Project Euclid](https://doi.org/10.1214/aop/1019160260), Section 5 (Theorem 11, Theorem 13, and Theorem 14).
- R. Kenyon, *Dominos and the Gaussian free field*, Ann. Probab. 29 (2001), 1128–1137, [Project Euclid](https://doi.org/10.1214/aop/1015345599), Section 2, Proposition 2.2.
