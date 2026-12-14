# The nearest-neighbor domino problem reduces to the domino problem on an FLC tiling set

Fix a finite shapeset $\mathcal S$ and a nonempty set $X$ of $\mathcal S$-tilings with finite local complexity. For every nearest-neighbor classical domino instance consisting of a finite alphabet $A$ and forbidden patterns $F$, one can effectively construct a finite label alphabet $B$, a symbolic-geometric tileset $\tau \subseteq \mathcal S \times B$, and a finite family $G$ of forbidden $\tau$-patterns such that

$$
\text{some configuration in } A^{\mathbb{Z}^2} \text{ avoids } F
\quad\Longleftrightarrow\quad
\text{some } \tau\text{-tiling avoids } G \text{ and projects into } X.
$$

Here $\mathcal S$ and $X$ are fixed, not part of the input. Finite local complexity supplies the fixed bounded-pattern numbering described on [the domino-problem definition page](geometric-tilings-and-the-domino-problem-on-a-se.md); the reduction therefore outputs each member of $G$ by a finite underlying-pattern index and finite labels. The finite list of allowed two-shape patterns of $X$ may likewise be hard-coded and need not be computable uniformly from a description of $X$.

Let $D_{\max}$ be the largest diameter of a shape in $\mathcal S$ after the rescaling used in the construction. The construction labels coding cells in grid-like placeholder tiles and takes $G=G_{\mathrm{grid}}\cup G_{\mathrm{coding}}\cup G_F$: the three parts, all made of labeled $D_{\max}$-patterns, enforce a square-grid structure, coherent labels, and avoidance of $F$. For this fixed geometric system, use finite tables of bounded patches up to translation and their [valid placement types](grid-like-patterns-encode-square-grid-configurations.md), recording which coding cells the vertices occupy and their grid adjacencies. Test avoidance of $F$ for every induced pattern in the table. These finite lookups do not presume decidability of geometric tests on arbitrary real inputs. A valid $\mathbb{Z}^2$ configuration labels a generic grid drawn over any tiling in $X$; conversely, the local grids in any allowed geometric tiling determine a valid $\mathbb{Z}^2$ configuration.

## Depends on

- [The classical and nearest-neighbor domino problems](classical-and-nearest-neighbor-domino-problems.md)
- [Geometric tilings and the domino problem on a set of tilings](geometric-tilings-and-the-domino-problem-on-a-se.md)
- [Grid-like and coherent patterns and their induced square-grid patterns](grid-like-patterns-encode-square-grid-configurations.md)

## Proof depends on

- [Shape boundaries have countably many maximal segments](shape-boundaries-have-countably-many-maximal-segments.md)

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and P. Vanier, "Decision problems on geometric tilings", *Theoretical Computer Science* 1067, article 115756, 2026, doi:10.1016/j.tcs.2026.115756; read in arXiv:2409.11739v2: the reduction and its two directions in Sections 3.1–3.3, in the proof of Theorem 13, with the numbering of that version.
