# Hausdorff distance between sets

The Hausdorff distance between two subsets of a metric space is the larger of the two directed distances, each the supremum over the points of one set of their distance to the other set. For nonempty bounded sets it is a finite number. For arbitrary sets the extended distance may be infinite, and the real-valued convention sends infinity to zero.

## Idea

A Hausdorff distance at most $r$ means that every point of each set lies at distance at most $r$ from the other set, so the two sets nearly cover each other. On nonempty bounded sets the distance is a pseudometric, and on arbitrary sets the extended distance is an extended pseudometric; neither separates a set from its closure, and the distance becomes a genuine metric on the nonempty compact subsets. For point-to-set distance, see [The distance to a set is 1-Lipschitz](../distance-to-a-set.md). For a concrete computation, see [Hausdorff distance between closed intervals](../../algebraic-topology/topological-data-analysis/persistence-modules-and-barcodes/hausdorff-edist-icc-icc.md). The statement pages state the linked Mathlib results with their own hypotheses and conventions.

## Statements

- [Extended Hausdorff distance](extended-distance.md)
- [Distance to a nonempty set and intersection with an open ball](distance-to-a-set-and-open-balls.md)
- [Real-valued Hausdorff distance](real-distance.md)
- [Finiteness for bounded nonempty sets](finite-distance.md)
- [Nonnegativity of the Hausdorff distance](nonnegativity.md)
- [Hausdorff distance from a set to itself](self-distance.md)
- [Symmetry of the Hausdorff distance](symmetry.md)
- [Triangle inequality with a finite first leg](triangle-inequality.md)
- [Zero Hausdorff distance and equality of closures](zero-and-closures.md)
- [Separation of closed sets at finite Hausdorff distance](zero-on-closed-sets.md)
- [The Hausdorff metric on nonempty compact sets](metric-on-nonempty-compacts.md)
- [Distance to a set compared with distance to a member](distance-to-a-set-compared-with-distance-to-a-member.md)

## Sources

- Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §7.1, Exercise 7.1.8(a–c), p. 262, poses the pseudometric laws for nonempty bounded sets and asks for examples of asymmetric directed distances and distinct sets at Hausdorff distance zero. Section 7.4, Exercise 7.4.15, p. 286, poses the metric-space result for nonempty compact sets.
