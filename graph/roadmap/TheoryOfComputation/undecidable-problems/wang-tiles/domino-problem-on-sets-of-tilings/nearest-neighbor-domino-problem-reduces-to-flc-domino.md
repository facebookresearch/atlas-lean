# The nearest-neighbor domino problem reduces to the domino problem on an FLC tiling set

Fix a finite shapeset $\mathcal S$ and a nonempty set $X$ of $\mathcal S$-tilings with finite local complexity. For every
nearest-neighbor classical domino instance consisting of a finite alphabet $A$ and forbidden patterns $F$, one can
effectively construct a finite symbolic-geometric tileset $\tau \subseteq \mathcal S \times B$ and a finite family $G$
of forbidden $\tau$-patterns such that

$$
\text{some configuration in } A^{\mathbb{Z}^2} \text{ avoids } F
\quad\Longleftrightarrow\quad
\text{some valid } \tau\text{-tiling avoids } G \text{ and projects into } X.
$$

Here $\mathcal S$ and $X$ are fixed, not part of the input. Finite local complexity supplies a finite list of allowed
two-shape patterns of $X$, which may therefore be hard-coded into the reduction and need not be computable uniformly
from a description of $X$.

The construction colors coding cells in grid-like placeholder tiles and takes
$G=G_{\mathrm{grid}}\cup G_{\mathrm{coding}}\cup G_F$: the three parts enforce a square-grid structure, coherent colors,
and avoidance of $F$. A valid $\mathbb{Z}^2$ configuration colors a generic grid drawn over any tiling in $X$; conversely,
the local grids in any allowed geometric tiling determine a valid $\mathbb{Z}^2$ configuration.

## Depends on

- [The classical domino problem is $\Pi^0_1$-complete](classical-domino-problem-is-pi-one-complete.md)
- [Geometric tilings and the domino problem on a set of tilings](geometric-tilings-and-the-domino-problem-on-a-se.md)
- [Grid-like patterns encode square-grid configurations in geometric tilings](grid-like-patterns-encode-square-grid-configurations.md)

## Proof depends on

None.

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and P. Vanier, "Decision problems on geometric tilings", *Theoretical Computer Science* 1067, article 115756, 2026, doi:10.1016/j.tcs.2026.115756; read in arXiv:2409.11739v2: the reduction and its two directions in Sections 3.1–3.3, in the proof of Theorem 13, with the numbering of that version.
