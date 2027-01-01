# Grid-like and coherent patterns and their induced square-grid patterns

Fix a finite shapeset $\mathcal S$ and a finite list $L$ of translation classes of allowed adjacent two-shape patterns. A geometric pattern is *locally allowed by $L$* when every adjacent pair in it belongs to $L$. Rescale so that each shape strictly contains a unit square and no two horizontal or vertical boundary segments of one shape are at integer distance, then choose an origin on each shape and draw the square grid of mesh $1/4$.

For $i,j\in\{0,1,2,3\}$, the $(i,j)$-*placeholder* for a shape chooses $i$ as its row-index residue and $j$ as its column-index residue modulo $4$. A grid cell is a *row cell* or *column cell* when its corresponding index lies in the chosen residue class, a *linking cell* when either condition holds, and a *coding cell* when both hold. For a finite alphabet $A$, a labeled placeholder tile assigns an element of $A$ to each of its coding cells.

For $r>0$, an *$r$-pattern* is a simply connected geometric $\mathcal S$-pattern locally allowed by $L$ for which some center $x$ has the square ball $B(x,r)$ inside the support, and which is minimal for that center: removing a tile breaks simple connectedness or the containment of $B(x,r)$. A labeled $r$-pattern is one whose projection is an $r$-pattern.

For $x_0,y_0\in\mathbb R$, put

$$
g_{x_0,y_0}=\{(x,y)\in\mathbb R^2:x-x_0\in\mathbb Z\text{ or }y-y_0\in\mathbb Z\}.
$$

A placeholder or labeled pattern is *grid-like* when some $g_{x_0,y_0}$ has no segment in common with a tile boundary or placeholder-cell boundary, contains no point shared by at least three tiles, and has every horizontal line crossing only row-cell interiors and every vertical line crossing only column-cell interiors. Such a pair $(x_0,y_0)$ is a *valid grid placement* for the pattern. A grid-like labeled pattern is *coherent* when any two coding cells at distance at most $1/4$ have the same label.

Given a coherent grid-like pattern and a valid grid placement, its *induced pattern* on $\mathbb{Z}^2$ assigns to each grid vertex in the support the label of the coding cell containing that vertex. Fix the placement when forming the induced pattern. Different valid placements can give different sets of vertices near the boundary. Require avoidance for every induced pattern.

## Depends on

- [Geometric tilings and the domino problem on a set of tilings](geometric-tilings-and-the-domino-problem-on-a-se.md)

## Proof depends on

- [Shape boundaries have countably many maximal segments](shape-boundaries-have-countably-many-maximal-segments.md)

## Sources

- B. Hellouin de Menibus, V. H. Lutfalla and P. Vanier, "Decision problems on geometric tilings", *Theoretical Computer Science* 1067, article 115756, 2026, doi:10.1016/j.tcs.2026.115756; read in arXiv:2409.11739v2: Section 3.1 and Definitions 14–16 and the induced-pattern construction in Sections 3.2.1–3.2.4, with the numbering of that version.
