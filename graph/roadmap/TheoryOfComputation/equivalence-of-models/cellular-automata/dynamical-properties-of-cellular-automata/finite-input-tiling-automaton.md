# The finite-input tiling automaton of Sablik and Theyssier

Fix the machine $M_i$ in the paper's standard enumeration. The construction uses a planar tile set $\tau_i$ for space-time diagrams of $M_i$, slowed so that its head takes two time steps to move one tape cell. It includes a blank tile $\beta_i$ and a start tile $\alpha_i$ and omits tiles for the final machine state. If a row contains $\alpha_i$, all cells to its left are blank and consecutive nonblank input symbols lie to its right, followed by blanks if that sequence ends. The first tile to the right represents the head in its initial state reading the first input symbol. These constraints allow an infinite input sequence; the tile constraints alone do not ensure finiteness.

The planar automaton $G_{\langle i\rangle}$ uses the local update of [$G_{\tau_i}$](conservative-erosion-automaton.md) but tests a smaller obstacle subshift. In addition to the constraints of $\Sigma_{G,\tau_i}$, a solid cell with arrow-coordinate marker $\bot$ must carry the tile $\alpha_i$, and a solid cell with a tile other than $\beta_i$ cannot sit immediately west of a liquid cell. The same $5\times5$ forbidden-neighborhood cases and $3\times3$ particle rules then apply with these allowed patterns. In particular, the modified test can erase a solid cell to the liquid background state $0$; it does not convert a liquid cell into a solid tile.

## Depends on

- [The conservative-erosion automaton of a tile set](conservative-erosion-automaton.md)
- [Wang tiles and valid tilings](../../../undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Sources

- M. Sablik and G. Theyssier, "Topological Dynamics of Cellular Automata: Dimension Matters", *Theory of Computing Systems* 48 (2011), 693–714, [doi:10.1007/s00224-010-9255-x](https://doi.org/10.1007/s00224-010-9255-x), §6, pp. 709–711 (space-time tiling conventions, the two additional constraints and the rule for $G_{\langle i\rangle}$); also [arXiv:0811.2731v2](https://arxiv.org/abs/0811.2731v2).
