# Can area-centroid moves make a simple polygon regular?

In the area-centroid variant of TOPP 60, start with a simple labeled planar $n$-gon $P=(p_1,\ldots,p_n)$, with $n\ge 3$. Write $g(P)$ for the area centroid of the region enclosed by the current polygon, not the arithmetic mean of its vertices. In the model of Guan, a move holds all vertices except $p_i$ fixed and follows a finite segment of the flow $\dot p_i=p_i-g(P)$, forward or backward. The centroid is evaluated at the current polygon throughout that segment. In general the path is not a slide along a line fixed at the start.

Can every such polygon be made regular in finitely many moves, with every polygon along every move remaining simple and the vertex labels staying in cyclic order?

## Depends on

- [Simple polygon boundary](../../../../../ComputerScience/computational-geometry-and-graphics/planar-and-combinatorial-geometry/polygons-and-triangulations/part-02/is-simple-polygon.md), for the starting and intermediate polygons.

## Proof depends on

The question does not assume an answer.

## Expansion

Separate the area centroid of the enclosed region from the one-vertex flow that uses it. Specify the time interval and the simplicity condition for each flow segment, then state what it means for a finite sequence of segments to end at a regular polygon. Use the Model in Guan's Section 1 for the flow and path conventions; do not substitute the vertex-average move rule.

## Remarks

Guan, arXiv:2607.22981v3 (October 23, 2026), Section 1: whichever centroid is used, orientation alone obstructs exact control from one simple polygon to another, and shape control when the motion is one-sided. The source is an unrefereed preprint.

## Sources

- [The Open Problems Project, problem 60](https://topp.openproblem.net/p60), for the area-centroid variant.
- Yongjie Guan, [*Exact Reachability under Vertex- and Area-Centroid Control*](https://arxiv.org/html/2607.22981v3), arXiv:2607.22981v3, Section 1, opening paragraphs, Model, Figure 1 and Theorem 1. The model specifies how the instantaneous area centroid governs a move and what it means for an execution to stay in the class of simple polygons.
