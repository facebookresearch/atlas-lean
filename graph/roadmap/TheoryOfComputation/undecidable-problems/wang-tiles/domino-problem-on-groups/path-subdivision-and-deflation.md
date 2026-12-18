# Path subdivision and deflation

Use the notions of [labelled graphs](labelled-graphs.md).

**Path subdivision.** The *path subdivision* $\mathcal B^*$ of a graph $\mathcal B$ has vertex set $V(\mathcal B) \sqcup E(\mathcal B)$ and, for each edge $c$ of $\mathcal B$, four edges: $(0, c, 0)$ from $c^-$ to $c^+$, $(0, c, 1)$ from $c^-$ to the vertex $c$, a loop $(1, c, 1)$ at $c$, and $(1, c, 0)$ from $c$ to $c^+$. If $\mathcal B$ is unoriented, the vertices $c$ and $c'$ of $\mathcal B^*$ are identified and $(i, c, j)' = (j, c', i)$. A $\mathcal B$-labelled graph $\eta : \mathcal H \to \mathcal B$ makes $\mathcal H^*$ a $\mathcal B^*$-labelled graph: a vertex $v$ of $\mathcal H$ has label $\eta(v)$, the vertex $e$ of $\mathcal H^*$ for an edge $e$ of $\mathcal H$ has label $\eta(e)$, and the edge $(i, e, j)$ has label $(i, \eta(e), j)$.

**Deflation.** For a $\mathcal B^*$-labelled graph $\beta : \mathcal G \to \mathcal B^*$, a *coherent path* is a path $(e_1, \dots, e_n)$ in $\mathcal G$ whose first and last vertices have labels in $V(\mathcal B)$ and whose edge labels are, for some edge $c$ of $\mathcal B$, either the single label $(0, c, 0)$, or $(0, c, 1)$, then $k \ge 0$ edges labelled $(1, c, 1)$, then $(1, c, 0)$; its label is $c$. The *deflation* $\mathcal G^\flat$ is the $\mathcal B$-labelled graph whose vertices are the vertices of $\mathcal G$ with label in $V(\mathcal B)$, keeping their labels, with one edge labelled $c$ from the first to the last vertex of each coherent path with label $c$.

## Depends on

- [Labelled graphs](labelled-graphs.md)

## Sources

- L. Bartholdi and V. Salo, "Simulations and the lamplighter group", *Groups, Geometry, and Dynamics* 16(4):1461–1514, 2022, doi:[10.4171/GGD/692](https://doi.org/10.4171/GGD/692); read as arXiv:2010.14299v2, whose numbering is used here: Section 2.4, Definition 2.10 (path subdivision), the functoriality of the path subdivision, and the deflation $\mathcal G^\flat$ with its coherent paths.
