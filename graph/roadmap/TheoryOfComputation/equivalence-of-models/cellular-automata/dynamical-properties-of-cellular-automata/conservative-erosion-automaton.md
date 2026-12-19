# The conservative-erosion automaton of a tile set

For a finite planar tile set $\tau$, Sablik and Theyssier's $G_\tau$ is a cellular automaton on $\mathbb Z^2$ with solid states $R_\tau=\tau\times X$ and liquid states $L=\{U,D,0\}$, where $X$ consists of the eight compass arrows and a central marker $\bot$. The tile coordinate obeys the tiling constraints. The arrow coordinate distinguishes the inside and outside regions of each solid cell, as in Figure 4. The allowed $3\times3$ obstacle patterns are taken from a rectangular solid obstacle surrounded by liquid, with the tile constraints and the $2\times2$ arrow constraints of §4.2. Call the resulting subshift $\Sigma_{G,\tau}$.

The rule examines a $5\times5$ neighborhood. If it is forbidden for $\Sigma_{G,\tau}$, it changes the center to $0$ only if the center is liquid, its inside region forms a forbidden pattern, or it forms a forbidden pattern with a neighbor; otherwise it leaves the center unchanged. If the neighborhood is allowed, it applies any applicable $3\times3$ rule of Figure 2 with the solid states $R_\tau$. If none applies, it keeps a solid center or sets a liquid center to $0$. In the liquid background, $U$ and $D$ are the particle states and $0$ is the background state.

## Depends on

- [Cellular automata on the integer lattice](../cellular-automata-on-z-d.md)
- [Wang tiles and valid tilings](../../../undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Sources

- M. Sablik and G. Theyssier, "Topological Dynamics of Cellular Automata: Dimension Matters", *Theory of Computing Systems* 48 (2011), 693–714, [doi:10.1007/s00224-010-9255-x](https://doi.org/10.1007/s00224-010-9255-x), §§2, 3.1 (Figure 2) and 4.2 (the obstacle patterns, Figure 4, and the local rule for $G_\tau$); also [arXiv:0811.2731v2](https://arxiv.org/abs/0811.2731v2).
