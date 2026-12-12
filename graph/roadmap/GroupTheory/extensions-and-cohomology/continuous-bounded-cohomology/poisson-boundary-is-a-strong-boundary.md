# The Poisson-Furstenberg boundary is a G-boundary

For every lcsc group $G$ and every symmetric spread-out generating probability measure $\mu$ on $G$, the Poisson-Furstenberg boundary $(B, \nu)$ of $(G, \mu)$ is a Bader-Furman $G$-boundary (and hence a Burger-Monod strong boundary), and remains so for every lattice $\Gamma < G$.

**Theorem (Zimmer, 1978; Kaimanovich, 2003; Bader–Furman, 2014).** Let $G$ be a locally compact second countable group and let $\mu$ be a spread-out generating Borel probability measure on $G$, with reflected measure $\check{\mu}(E) = \mu(E^{-1})$. Let $(B, \nu)$ and $(\check{B}, \check{\nu})$ be the Poisson–Furstenberg boundaries of $(G, \mu)$ and $(G, \check{\mu})$. Then:

1. $(B, \check{B})$ is a Bader–Furman boundary pair for $G$ and for every lattice $\Gamma < G$: both actions are Zimmer-amenable and both projections $B \times \check{B} \to B$ and $B \times \check{B} \to \check{B}$ are relatively isometrically ergodic.
2. In particular, when $\mu$ is symmetric ($\check{\mu} = \mu$), $(B, \nu)$ is a Bader–Furman $G$-boundary (and hence a Burger–Monod strong $G$-boundary, with $B \times B$ isometrically ergodic), so every lcsc group admits a strong $G$-boundary.

## Depends on

- [Poisson-Furstenberg boundary of a random walk on a locally compact group](poisson-furstenberg-boundary.md)
- [Isometric ergodicity, Bader-Furman boundary pairs, and strong boundaries](double-ergodicity-and-strong-boundaries.md)

## Proof depends on

- [Poisson-Furstenberg boundary of a random walk on a locally compact group](poisson-furstenberg-boundary.md)
- [Isometric ergodicity, Bader-Furman boundary pairs, and strong boundaries](double-ergodicity-and-strong-boundaries.md)
- [Zimmer-amenable G-space](zimmer-amenable-g-space.md)

## Expansion

Split out: (1) Zimmer's theorem that the Poisson–Furstenberg boundary $(B, \nu)$ is a Zimmer-amenable $G$-space (Zimmer 1978); (2) Martingale Convergence Theorem for $\check{\mu}$-harmonic functions $h_D(g) = \check{\nu}(g^{-1}D)$ along random walk paths; (3) Poincaré recurrence for the measure-preserving skew-product shift $\widetilde{T}(\omega, x) = (T\omega, \omega_1 x)$ on $(\Omega \times B, \mu^{\mathbb{N}} \times \nu)$ yielding Bader–Furman's contraction lemma; (4) deduction of relative isometric ergodicity of $B \times \check{B} \to B$ via Dirac-mass concentration on separable metric fibers (Bader–Furman Theorem 2.7; Kaimanovich 2003); and (5) inheritance of boundary pairs by lattices (Bader–Furman Proposition 2.2(iv)).

## Sources

- Uri Bader and Alex Furman, *Boundaries, rigidity of representations, and Lyapunov exponents*, Proceedings of the ICM 2014 Seoul, Vol. III, 71–96, [arXiv:1404.5107v1](https://arxiv.org/abs/1404.5107v1), Section 2, Theorem 2.7, Proposition 2.2(iv), and Remarks 2.4(1).
- Vadim A. Kaimanovich, *Double ergodicity of the Poisson boundary and applications to bounded cohomology*, Geom. Funct. Anal. 13 (2003), 852–861, [DOI 10.1007/s00039-003-0433-8](https://doi.org/10.1007/s00039-003-0433-8).
- Robert J. Zimmer, *Amenable ergodic group actions and an application to Poisson boundaries of random walks*, J. Funct. Anal. 27 (1978), 350–372, [DOI 10.1016/0022-1236(78)90013-7](https://doi.org/10.1016/0022-1236(78)90013-7).
