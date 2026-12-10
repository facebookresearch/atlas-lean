# Euler's formula for graphs drawn on the sphere

Let $G$ be a finite connected undirected graph with at least one vertex, and fix a crossing-free drawing of $G$ on the two-dimensional sphere $S^2$. Loops and parallel edges are allowed. Let $v$ and $e$ be the numbers of vertices and edges, counting each loop and each parallel edge as one edge, and let $f$ be the number of connected components of the complement of the drawn vertices and edges. Then

$$
v-e+f=2.
$$

## Depends on

- [Crossing-free finite graph drawings on the sphere](crossing-free-graph-drawings-on-the-sphere.md)

## Proof depends on

- [Euler's formula for connected plane multigraphs](euler-formula-for-plane-multigraphs.md)
- [Stereographic projection as a partial diffeomorphism](../../../../../differential-geometry/differentiable-manifolds/riemannian-geometry/conformal-classes-of-riemannian-metrics/stereographic-partial-diffeomorph.md)
- [A punctured open ball is connected in dimension at least two](../../../../../../Analysis/banach-spaces/normed-spaces/path-connectedness-in-normed-spaces/is-connected-ball-diff-singleton.md)
- [The complement of a closed ball is connected in dimension at least two](../../../../../../Analysis/banach-spaces/normed-spaces/path-connectedness-in-normed-spaces/is-connected-compl-closed-ball.md)

## Remarks

The [straight-line plane version of Euler's formula](../../../../../../GraphTheory/planar-graphs-and-minors/euler-s-formula-for-connected-plane-graphs.md) concerns a different class of drawings.

## Expansion

Derived here, not stated by the cited sources: Choose a pole $p$ in a spherical face $F$, away from the drawing. Such a point exists since a finite union of vertices and simple curves has empty interior. Stereographic projection from $p$ is a homeomorphism from $S^2\setminus\{p\}$ to the plane. Applying it to the drawing preserves vertices, edge incidences and the absence of crossings.

Derived here, not stated by the cited sources: The drawing is closed, and the faces are open since the sphere is locally connected. A small coordinate disk $U$ about $p$ lies in $F$, and $U\setminus\{p\}$ is connected. Any separation of $F\setminus\{p\}$ would have this punctured disk wholly on one side and would extend to a separation of $F$ by putting $p$ on that side. Thus only the face $F$ changes on removing $p$, and it stays connected. The homeomorphism carries these components bijectively to the plane faces. The image of $S^2\setminus U$ is compact, so the image of $F\setminus\{p\}$ contains the connected exterior of a sufficiently large closed disk. It is the unbounded plane face, which is counted. The plane Euler formula now applies with the same $v$, $e$ and $f$.

## Sources

- S. Felsner, [*Geometric Graphs and Arrangements*](https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf), Vieweg, 2004 (author's copy dated 16 December 2003), §1.3, pp. 3–4, Fig. 1.3, Theorem 1.3, and the sentence following its proof about loops and multiple edges.
- D. S. Richeson, [*Euler's Gem: The Polyhedron Formula and the Birth of Topology*](https://divisbyzero.com/eulers-gem/), Princeton University Press, 2008, Chapter 13, pp. 119–121, Figs. 13.1–13.4 and the displayed Euler formula, including curved edges, loops, parallel edges, the unbounded face viewed on the sphere, and the single-vertex base case.
- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, §2 (p. 7), the application of Euler's formula to the spherical arrangement.
