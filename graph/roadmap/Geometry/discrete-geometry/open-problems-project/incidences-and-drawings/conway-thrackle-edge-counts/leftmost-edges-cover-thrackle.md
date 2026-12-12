# Leftmost choices cover the edges of a straight-line thrackle in general position

Let $G=(V,E)$ be a finite simple graph drawn by straight segments in the oriented Euclidean plane, with distinct vertex points and no three collinear. Each segment avoids vertices other than its endpoints. Incident edges meet only at their common endpoint, and nonincident edges meet in a proper crossing of their interiors. Call a vertex $v$ pointed if all its incident segments lie in a closed half-plane bounded by a line through $v$. At each pointed vertex with at least one incident edge, select the first incident edge in clockwise order around that half-plane. Select nothing at the other vertices. Every edge of $G$ is selected at one or both of its endpoints.

## Depends on

- [Leftmost edge at a pointed vertex](leftmost-incident-edge.md).
- [Points in general position in the plane](../../../part-04/partitioning-complete-geometric-graphs-into-plan/in-general-position.md).
- [Topological thrackle drawing](../topological-thrackle-drawing.md), here with straight segments and no three collinear vertices.

## Proof depends on

The geometric exclusion is the opposite-half-plane argument in the cited proof, Figure 2(b).

## Sources

- J. Pach and E. Sterling, [*Conway’s conjecture for monotone thrackles*](https://doi.org/10.4169/amer.math.monthly.118.06.544), *American Mathematical Monthly* 118 (2011), 544–548; [author copy](https://cs.nyu.edu/~pach/publications/monotonethrackle110209.pdf), §1, pp. 1–2: the drawing and crossing conventions on p. 1, the no-three-collinear convention before Theorem 1, and the proof of Theorem 1 and Figure 2(a)–(b) on p. 2.
