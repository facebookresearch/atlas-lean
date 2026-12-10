# Leftmost choices cover the edges of a straight-line thrackle in general position

Let $G=(V,E)$ be a finite simple graph drawn by straight segments in the oriented Euclidean plane, with distinct vertex points and no three collinear. Each segment avoids vertices other than its endpoints. Incident edges meet only at their common endpoint, and nonincident edges meet in a proper crossing of their interiors. At a vertex $u$ select the leftmost incident edge if one exists, where $uv$ is leftmost at $u$ when no other neighbor of $u$ lies in the open half-plane to the left of the directed line from $u$ to $v$. At most one edge is selected at each vertex. Every edge of $G$ is selected at one or both of its endpoints.

## Depends on

- [Leftmost edge at a vertex](leftmost-incident-edge.md).
- [Points in general position in the plane](../../../part-04/partitioning-complete-geometric-graphs-into-plan/in-general-position.md).
- [Topological thrackle drawing](../topological-thrackle-drawing.md), here with straight segments and no three collinear vertices.

## Proof depends on

The geometric exclusion is the opposite-half-plane argument in the cited proof, Figure 2(b).

## Sources

- J. Pach and E. Sterling, [*Conway’s conjecture for monotone thrackles*](https://doi.org/10.4169/amer.math.monthly.118.06.544), *American Mathematical Monthly* 118 (2011), 544–548; [author copy](https://cs.nyu.edu/~pach/publications/monotonethrackle110209.pdf), §1, p. 2, proof of Theorem 1 and Figure 2(a)–(b).
- J. Pach, [*The Beginnings of Geometric Graph Theory*](https://doi.org/10.1007/978-3-642-39286-3_17), *Erdős Centennial* (2013), 465–484; [author copy](https://cs.nyu.edu/~pach/publications/beginnings020713.pdf), §4, p. 7, definition of geometric graph and the paragraph on Perles’s proof of Theorem 9.
