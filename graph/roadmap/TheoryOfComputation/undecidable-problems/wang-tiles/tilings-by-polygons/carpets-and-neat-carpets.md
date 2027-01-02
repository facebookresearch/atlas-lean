# Carpets, seamless carpets and neat carpets of polygon tiles

Carpets are finite gluings of polygon tiles into a disk placed in the plane, possibly overlapping itself; a carpet is neat within a radius when every vertex near the origin has the total angle of a vertex of a tiling.

Let $\mathcal T$ be a finite set of prototiles, each a computable polygon, as on [Polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md).

- A *carpet* over $\mathcal T$ is a topological disk obtained by gluing finitely many tiles, copies of prototiles of $\mathcal T$, so that the angles of the tiles at each interior vertex sum to $360^\circ$. A carpet comes with a placement in the Euclidean plane, which gives each point of each tile real coordinates. The placement may overlap itself, so that a point of the plane may lie in several tiles. A carpet whose placement does not overlap itself is a *patch*, as on [Polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md).
- The *combinatorial gluing* of a carpet records (1) its tiles, each a copy of a given prototile; (2) which tile vertices are glued together, as a partition of all tile vertices into classes of coinciding points; and (3) for every edge of every tile, the other tile edges and pieces of boundary that it overlaps in positive length, listed in their order along the edge.
- A carpet or patch is *seamless* if its combinatorial gluing and the placement of its first tile together fix the positions of all its tiles.
- The *distance* between two points of a carpet is the Euclidean distance between the points of the plane where its placement puts them.
- A vertex of a carpet is *neat* if either it is an interior vertex and the angles of the tiles around it sum to $2\pi$, or it is a boundary vertex and the tiles around it are contiguous and their angles sum to $\pi$. A carpet is *neat within radius $< r$* when all of its vertices whose distance from the origin is less than $r$ are neat.
- A carpet is *anchored* if one tile of its combinatorial gluing is chosen and placed so that its center of gravity is the origin, in a canonical rotation such as that of its prototile.
- For $\mathcal T$, $\rho$ is the least radius such that, for every prototile, the disk of radius $\rho$ about its center of gravity covers it; $A_{\min}$ is the least area of a prototile; and $D_r$ is the disk of radius $r$ about the origin.

## Depends on

- [Polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md)

## Proof depends on

None.

## Sources

- E. D. Demaine and S. Langerman, "Tiling with three polygons is undecidable", in *41st International Symposium on Computational Geometry (SoCG 2025)*, LIPIcs 332, paper 39, 2025, doi:[10.4230/LIPIcs.SoCG.2025.39](https://doi.org/10.4230/LIPIcs.SoCG.2025.39) (CC BY 4.0, read first-hand): Section 4.2, the definitions before Lemma 4.5, between Lemmas 4.5 and 4.6, and before Lemma 4.7 (pp. 39:12–39:13).
