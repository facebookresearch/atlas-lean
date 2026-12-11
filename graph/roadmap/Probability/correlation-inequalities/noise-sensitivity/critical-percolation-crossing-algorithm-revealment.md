# Low-revealment algorithms for critical percolation crossings

Let $m$ tend to infinity and consider the indicator of an open left-to-right crossing. For critical site percolation on the triangular lattice, use the grid approximations to a square of side $m$ in Schramm–Steif §4.1, for example the union of the dual hexagons contained in the square. For critical bond percolation on the square lattice, use an $(m+1)\times m$ box. Each crossing indicator can be determined by a randomized decision algorithm with an independent seed. The maximum probability $\delta_m$ of querying any fixed input bit satisfies the following bounds:

- **Triangular site case:** $\delta_m\le m^{-1/4+o(1)}$, meaning that for each $\eta>0$ there is $C_\eta<\infty$ with $\delta_m\le C_\eta m^{-1/4+\eta}$ for sufficiently large $m$.
- **Square bond case:** $\delta_m\le C m^{-a}$ for some constants $C,a>0$. No numerical value of $a$ is claimed.

The maximum is over sites in the first case and bonds in the second case. It includes bits near the boundary; controlling only bulk queries does not suffice.

## Depends on

- [Schramm–Steif revealment bound for a Fourier level](schramm-steif-revealment-fourier-level-bound.md) (the decision algorithm and its revealment)
- [Critical triangular site percolation law](../../percolation/conformal-invariance-of-percolation/critical-site-percolation-and-exploration/critical-law.md)
- [Site crossing between boundary arcs](../../percolation/conformal-invariance-of-percolation/critical-site-percolation-and-exploration/crossing.md)
- [Critical bond percolation measure on the square lattice](../../percolation/crossings/russo-seymour-welsh-theory/russo-seymour-welsh-bounds-for-critical-bond-per/critical-bond-measure.md)
- [Left–right crossing event of a general rectangle](../../percolation/crossings/russo-seymour-welsh-theory/rectangles-crossings-annuli-and-the-box-crossing/horizontal-crossing-event.md)

## Proof depends on

- [Critical triangular site percolation exploration](../../percolation/conformal-invariance-of-percolation/critical-site-percolation-and-exploration/critical-site-percolation-exploration.md)
- [Arm bounds for critical crossing revealment](critical-percolation-arm-bounds-for-revealment.md)

## Proof sketch

Choose a starting edge uniformly along the right side of the domain. In the triangular case, explore the chordal interface from this split point toward the top or left side, querying only as needed to determine the interface. Its exit is on the left precisely when an open path joins the left side to the portion of the right side above the split. The interface with colors reversed toward the bottom or left side decides the same question below the split. Together they determine the full crossing. The square bond case uses the corresponding interface between primal and dual colors, querying edge bits with the coloring in Schramm–Steif Figure 4.2.

For a given hexagon, touching the interface forces paths of both colors toward the two colored boundary arcs. Schramm–Steif's Lemma 4.3 bounds this by a two-arm event up to the nearer boundary scale and, when the farther scale is sufficiently large, a half-plane one-arm event across a disjoint annulus. Average this bound over the uniformly chosen start: the probability that the farther scale is in a dyadic interval of upper radius $r$ is $O(r/m)$. The two triangular arm exponents used here are $1/4$ for the opposite-color full-plane two-arm event and $1/3$ for the half-plane one-arm event. Their estimates between two radii give the uniform exponent $1/4$ after the dyadic sum, including sites near the boundary. The analogous square-lattice arm bounds need only polynomial decay, which gives some positive exponent, not the triangular exponent.

## Sources

- O. Schramm and J. E. Steif, [*Quantitative noise sensitivity and exceptional times for percolation*](https://doi.org/10.4007/annals.2010.171.619), Ann. of Math. (2) 171 (2010), 619–672, §3, equations (3.5)–(3.6), and §4.1, Theorem 4.1 and Lemma 4.3; [arXiv:math/0504586](https://arxiv.org/abs/math/0504586).
