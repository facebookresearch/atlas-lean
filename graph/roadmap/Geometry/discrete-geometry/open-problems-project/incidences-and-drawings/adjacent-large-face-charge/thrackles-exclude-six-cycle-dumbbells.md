# The four six-cycle dumbbells with a common path are not thrackleable

For an integer $s$ with $0\le s\le 3$, let $D_s$ be the simple graph consisting of two cycles of length $6$ whose intersection is exactly a path of $s$ edges, with no other vertices or edges in the graph. For $s=0$, their intersection is a single vertex. In Fulek and Pach's notation $D_s=\operatorname{DB}(6,6,-s)$. None of these four graphs admits a topological thrackle drawing in the plane.

## Depends on

- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md): the two cycles are taken as subgraphs, without choosing starting points or orientations.
- [Topological thrackle drawing](../topological-thrackle-drawing.md).

## Proof depends on

The published proof uses planarity testing and Theorem 5.1 of Lovász, Pach and Szegedy.

## Expansion

Separate the computer-assisted exclusions of $s=0,1,2$ from the $s=3$ case. For the computational cases, record the planarity test for candidate orders of crossings, including how it enforces proper crossings, and what the backtracking tests. For $s=3$, record Theorem 5.1, which excludes three internally disjoint length-$3$ paths between the same two vertices, and its path-type lemmas.

Derived here, not stated by the cited sources: justify any perturbation needed to order coincident crossings without changing which pairs of edges meet. Lovász, Pach and Szegedy explicitly assume that no three edges cross at the same interior point.

## Sources

- R. Fulek and J. Pach, [*A Computational Approach to Conway's Thrackle Conjecture*](https://doi.org/10.1007/978-3-642-18469-7_21), GD 2010 proceedings, LNCS 6502 (2011), §1, p. 227 (dumbbells and subgraph restriction), and §4, pp. 234–235 (case attribution, computation and Lemma 4).
- R. Fulek and J. Pach, [*A computational approach to Conway's thrackle conjecture*](https://doi.org/10.1016/j.comgeo.2011.02.001), *Computational Geometry* 44 (2011), 345–355; [authors' copy](https://archiveweb.epfl.ch/dcg.epfl.ch/wp-content/uploads/2018/10/thrckl.pdf), §1, p. 1 (dumbbells), and §4, pp. 8–9 (case attribution, computation and Lemma 6).
- L. Lovász, J. Pach and M. Szegedy, [*On Conway's Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), 369–376, §1, pp. 369–370 (drawing conventions), and §5, Theorem 5.1 and its proof, pp. 375–376.
