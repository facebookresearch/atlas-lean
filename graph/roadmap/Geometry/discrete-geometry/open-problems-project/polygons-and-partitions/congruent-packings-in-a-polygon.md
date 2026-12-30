# Congruent packings in a polygon

In TOPP 73 the input is a polygon $P$ in the plane and an integer $n\ge 1$. Polygons here are closed regions bounded by simple polygons. Neither the container nor the pieces have to be convex.

Choose a rule for the allowed motions $G$:

- In the unrestricted problem, each copy may be translated, rotated or reflected, in any combination.
- In the restricted problem, each copy must come from the same original by rotations and translations alone.

For a **congruent packing**, choose one polygon $Q$ and place $n$ copies $Q_i=g_i(Q)$ by motions $g_i$ from $G$. Write $\mathcal C_G(P,n)$ for the set of all such families $(Q_1,\ldots,Q_n)$ satisfying

$$
Q_i\subseteq P\quad(1\le i\le n),\qquad
\operatorname{int}(Q_i)\cap\operatorname{int}(Q_j)=\varnothing\quad(1\le i<j\le n).
$$

The choice of $Q$, including its size, is part of the packing. Pieces may touch along their boundaries and need not fill $P$.

## Depends on

- [Simple polygons](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md)
- [The region bounded by a polygon](../../part-04/visibility-among-disjoint-segments/is-region.md)
- [Rigid motions](../../part-01/platonic-solids-and-regular-polytopes/isom.md) in dimension two for the unrestricted rule.
- [Direct rigid motions of the plane](../../packings-and-coverings/universal-planar-covers/moser-s-worm-problem/move.md) for the restricted rule.

## Proof depends on

This defines the admissible configurations in the question.

## Sources

- R. Nandakumar, [*Congruent Partitions of Polygons*](https://topp.openproblem.net/p73), The Open Problems Project, problem 73 (2009, revised 2011), Statement and Partial and Related Results, item 3 (motion rules).
- R. Nandakumar, [*‘Congruent Partitions’ of Polygons – a Short Introduction*](https://arxiv.org/abs/1002.0122v3), arXiv:1002.0122v3 (2010), §1, p. 1 (basic problem, positive piece count and finite sides), and §2, items 5, 7 and 8 (nonconvex pieces, general input polygons and the separate variant allowing overlap or overhang).
