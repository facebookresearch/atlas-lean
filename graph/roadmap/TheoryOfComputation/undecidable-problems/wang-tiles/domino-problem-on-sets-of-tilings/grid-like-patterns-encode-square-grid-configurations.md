# Grid-like patterns encode square-grid configurations in geometric tilings

Fix a finite shapeset $\mathcal S$ and a finite list $L$ of allowed two-shape patterns. Rescale so that each shape
strictly contains a unit square and no two horizontal or vertical boundary segments of one shape are at integer distance,
then put a square grid of mesh $1/4$ on each shape. A *placeholder* chooses one residue class modulo $4$ for rows and one
for columns; cells in both chosen classes are *coding cells*.

For $r>0$, an *$r$-pattern* is a simply connected geometric $\mathcal S$-pattern locally allowed by $L$ for which some
center $x$ has the square ball $B(x,r)$ inside the support, and which is minimal for that center: removing a tile breaks
simple connectedness or the containment of $B(x,r)$. A labeled $r$-pattern is one whose projection is an $r$-pattern.

A placeholder or labeled pattern is *grid-like* when there is a translated unit grid $g_{x_0,y_0}$ such that no segment
of that grid lies in a tile boundary or placeholder-cell boundary, the grid contains no point shared by at least three
tiles, and each horizontal or vertical grid line crosses only cells marked as row or column cells, respectively. A
grid-like colored pattern is *coherent* when any two coding cells at distance at most $1/4$ have the same color.

A coherent grid-like pattern induces a pattern on $\mathbb{Z}^2$: at each grid vertex in its support, take the color of
the coding cell containing the vertex. Coherence makes this induced pattern independent of the valid translated unit
grid chosen. If a set $X$ of $\mathcal S$-tilings has finite local complexity and $D_{\max}$ is the largest shape
diameter, then only finitely many labeled $D_{\max}$-patterns occur, and whether one is grid-like is decidable.

## Depends on

- [Geometric tilings and the domino problem on a set of tilings](geometric-tilings-and-the-domino-problem-on-a-se.md)

## Proof depends on

None.

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and P. Vanier, "Decision problems on geometric tilings", *Theoretical Computer Science* 1067, article 115756, 2026, doi:10.1016/j.tcs.2026.115756; read in arXiv:2409.11739v2: Section 3.1 and Definitions 14–16 and the induced-pattern construction in Sections 3.2.1–3.2.4, with the numbering of that version.
