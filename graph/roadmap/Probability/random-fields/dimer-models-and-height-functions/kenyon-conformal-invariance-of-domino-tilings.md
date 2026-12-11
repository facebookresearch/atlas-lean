# Kenyon’s conformal invariance of distinct-point domino height moments

Let $U\subset\mathbb C$ be a bounded smooth Jordan domain with a marked point $d_0\in\partial U$ and let $P_\varepsilon$ be a simply connected Temperleyan approximation with mesh $\varepsilon\downarrow0$. In Kenyon’s convention this is formed from an even polyomino, whose corner squares are all of type $B_1$, by removing a $B_1$ square at its outer boundary. In the square-centre coordinates of the paper, $B_1$ means parity $(0,1)$ in mesh units. The lattice boundary is within $O(\varepsilon)$ of $\partial U$ and locally follows the half-space of its directed tangent. The removed square is within $O(\varepsilon)$ of $d_0$, with the straight horizontal or vertical boundary near it as in §5.3.

Give the domino tilings of $P_\varepsilon$ the uniform law. Use the integer Thurston height $h_\varepsilon$ at the corners of its squares, fixing the same boundary normalization for every tiling. Write $h^0_\varepsilon=h_\varepsilon-\mathbb E h_\varepsilon$. For any integer $m\ge2$, any pairwise distinct interior points $z_1,\ldots,z_m\in U$, and lattice corners $z_j^\varepsilon$ within $O(\varepsilon)$ of $z_j$, the mixed moment

$$
\mathbb E\!\left[\prod_{j=1}^m h^0_\varepsilon(z_j^\varepsilon)\right]
$$

has a finite limit as $\varepsilon\downarrow0$. This limit is invariant under a conformal bijection to another such domain carrying the marked point and each observation point to the corresponding points there. The assertion concerns one factor at each distinct point, not repeated observations at a single point.

## Depends on

- [Thurston’s integer domino height](thurston-dimer-height-function.md)

## Proof depends on

- [Determinant of centered domino edge indicators](kenyon-centered-edge-determinant.md)
- [Kenyon’s determinantal local statistics](kenyon-local-statistics-and-inverse-kasteleyn-formula.md)
- [Asymptotics of Kenyon’s inverse Kasteleyn coupling function](kenyon-discrete-harmonic-coupling-function-asymptotics.md)
- [Conformal invariance of the planar Dirichlet Green function](../gaussian-free-field/conformal-invariance-of-dirichlet-inner-product-and-green-function.md)

## Expansion

State and link the interior-endpoint contour formula of Proposition 2.2 of *Dominos and the Gaussian free field*, Eq. (5) on p. 5 of the author’s version. The disjoint paths end at distinct interior points; unlike the boundary-component formula of Proposition 20 in the 2000 paper, this does not permit repeated factors at the same observation point. Link the corresponding separated-path discretization and boundary-end estimates from the proof of Proposition 20, pp. 784–788. The explicit Green-function pairing formula uses the skew reciprocal-difference determinant in §3 of the 2001 paper; it is a separate result from finite conformally invariant limits.

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, §1, p. 760, the paragraph after Theorem 1 (distinct interior points); §2.1–2.2, pp. 762–764 (parity, exposed square and height); §5.3, pp. 774–775 (approximants); §6.1, pp. 783–788 (the determinant-integral argument).
- R. Kenyon, [*Dominos and the Gaussian free field*](https://doi.org/10.1214/aop/1015345599), Ann. Probab. 29 (2001), 1128–1137; [author’s version, arXiv:math-ph/0002027v1](https://arxiv.org/pdf/math-ph/0002027v1), §§2.1 and 2.3, pp. 3–5 of the author’s version (simply connected setup and Proposition 2.2, the distinct-point contour formula credited to the 2000 paper).
