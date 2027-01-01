# Each pair of vertices lies in two triangles of each part

Let $X=\{1,\ldots,6\}$ and let $\mathcal D$ be an [admissible triangle division](admissible-triangle-divisions.md) on $X$. For every two-element subset $E$ of $X$, each part of $\mathcal D$ contains exactly two triangles that contain $E$.

## Proof

Write $E=\{v,w\}$ and take the colored link at $v$. Three same-colored edges forming a triangle in the link would give three faces of the same part in the tetrahedron obtained by adding $v$. Thus the link has no monochromatic triangle.

If three edges incident to $w$ had the same color, the three edges joining their other endpoints would all have the other color, again giving a monochromatic triangle. There are four edges incident to $w$ and at most two have either color, so exactly two have each color. These edges correspond to the four triangles through $E$, with their colors recording the two parts.

## Depends on

- [Admissible triangle divisions](admissible-triangle-divisions.md)

## Proof depends on

- [The colored link of a vertex in a triangle division](colored-link-of-a-triangle-division.md)

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of S₆, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303. The count follows from the tetrahedron condition and edge-color rule in arXiv:0710.5916v1 (2007), §1.2, p. 2.
