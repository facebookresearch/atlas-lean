# A moving chain for equal-area polygons

Abbott, Abel, Charlton, Demaine, Demaine and Kominers proved that any finite set of polygons of equal area has a common hinged dissection that can fold continuously, without self-intersection, between the polygons (Discrete Comput. Geom. 47 (2012), Theorem 1).

This is the statement that for any nonempty finite family of simple planar polygons of the same area, there is a single chain of polygonal pieces hinged at vertices that can form each polygon. More precisely, each target has a configuration in which the pieces tile its region, and the chain can move continuously between any two of these configurations in the plane without crossings or overlap of piece interiors. The pieces and their hinges are the same for every target; only their placements change.

The Open Problems Project records problem 47 as settled by this result (status line, read 9 December 2026).

## Depends on

- [Simple polygons](../../../../../ComputerScience/computational-geometry-and-graphics/planar-and-combinatorial-geometry/polygons-and-triangulations/part-03/simple-polygons.md): the targets bound planar regions of equal area.
- [Pieces and hinges of a hinged figure](../pieces-and-hinges-of-a-hinged-figure.md): the incidence graph of the construction is a chain.
- [Planar configurations of a hinged figure](../planar-configurations-of-a-hinged-figure.md): both tilings and intermediate placements must be legal.

## Proof depends on

- [A common static hinged dissection of equal-area polygons](common-static-hinged-dissection.md) gives one figure with a placement for every target.
- [A hinged refinement whose planar configurations are connected by motion](motion-between-configurations-of-a-hinged-refinement.md) gives one open chain with a legal motion between any two of its configurations.

Take the static figure from Corollary 7 and refine it by the construction in §4. A refining map sends each small piece into a piece of the static figure. Composing that map with each target placement gives a placement of the refined pieces in the same region (Lemma 2). Theorem 9 connects these induced configurations by legal motions of that one refinement. The intermediate placements need not tile any of the target polygons. The proof uses fixed pieces and hinges during each motion, not new cuts taken during the motion.

## Sources

- [The Open Problems Project, problem 47](https://topp.openproblem.net/p47), for the question about a pair of polygons.
- Abbott et al., [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), Theorem 1 (existence and motion), Corollary 7 and §4.
