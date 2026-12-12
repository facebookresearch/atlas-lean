# The conservative-erosion cellular automaton $G_\tau$

Let $\tau$ be a finite set of Wang tiles. Sablik and Theyssier's two-dimensional cellular automaton $G_\tau$ has liquid states $L=\{U,D,0\}$ and solid states

$$
R_\tau=\tau\times\{\downarrow,\uparrow,\leftarrow,\rightarrow,\swarrow,\searrow,\nwarrow,\nearrow,\bot\}.
$$

Its obstacle subshift $\Sigma_{G,\tau}$ consists locally of rectangular solid regions separated from liquid by a boundary, with the $\tau$-components forming a valid Wang tiling and the arrow-components forming concentric square layers around a unique central $\bot$. On a $5\times5$ forbidden neighborhood, $G_\tau$ erases a liquid cell, a solid cell whose inward region is forbidden, or a solid cell belonging to a forbidden pair; otherwise it applies the $U/D$ particle rules of Figure 2 of the source on a $3\times3$ neighborhood, leaves an unmatched solid cell fixed, and turns an unmatched liquid cell into $0$.

A finite valid obstacle is therefore an odd square of solid cells, centered at $\bot$, whose tile components satisfy the matching rules. The rule is *conservative erosion*: an invalid finite solid pattern eventually enters $\Sigma_{G,\tau}$, while a valid $n\times n$ obstacle with odd $n\ge7$ permanently preserves its centered $(n-4)\times(n-4)$ obstacle.

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)
- [Wang tiles and valid tilings](../../../undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

None: this page states the construction from Section 4.2 of the source.

## Sources

- M. Sablik and G. Theyssier, "Topological dynamics of cellular automata: dimension matters", *Theory of Computing Systems* 48(3):693–714, 2011 (published online 2010), doi:10.1007/s00224-010-9255-x; read in arXiv:0811.2731v2: Section 4.2, Figures 2 and 4, and Lemmas 4 and 5.
