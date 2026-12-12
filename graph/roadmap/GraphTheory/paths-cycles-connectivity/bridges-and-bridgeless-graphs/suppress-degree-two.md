# Suppressing the vertices of degree two

**Suppressing the vertices of degree two** of `G`. The vertices are those of `G` whose degree
(the number of neighbours, `(G.neighborSet v).ncard`) is not `2`; two of them are adjacent when a
path of `G` joins them through vertices of degree two only. For a finite tree this is the tree
obtained by repeatedly replacing a vertex of degree two and its two edges by a single edge
between its two neighbours.
