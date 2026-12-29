# Optimizing a fair partition of a convex polygon

**Question as posed (TOPP 67).** The primary question asks whether every convex polygon admits a partition into $n$ convex pieces of equal area and equal perimeter for every integer $n\ge 1$. Given that a fair partition exists, TOPP also asks how to find one minimizing the total cut length or the sum of the piece perimeters. The entry asks for higher-dimensional analogues and, conditional on a negative answer to planar existence, a test for feasibility.

**Published result.** Akopyan, Avvakumov and Karasev proved planar existence for every number of pieces. That existence theorem is not a minimum-cut algorithm.

**The two costs.** The sum of the piece perimeters is the perimeter of the polygon plus twice the total cut length, so both costs have the same minimizers, and a fair partition with the least cut length exists: see [Fair partitions of a convex polygon with the least cut length](../../../convex-geometry/combinatorial-convexity/fair-partitions-of-convex-polygons/fair-partitions-with-least-cut-length.md). How to find one is not settled there.

## Depends on

- [Convex fair partitions](../../../convex-geometry/combinatorial-convexity/fair-partitions-of-convex-polygons/is-convex-fair-partition.md)
- [Every convex polygon has convex fair partitions](../../../convex-geometry/combinatorial-convexity/fair-partitions-of-convex-polygons/convex-fair-partition-exists-holds.md)
- [Fair partitions of a convex polygon with the least cut length](../../../convex-geometry/combinatorial-convexity/fair-partitions-of-convex-polygons/fair-partitions-with-least-cut-length.md)

## Proof depends on

The question does not assume an answer.

## Expansion

The planar question of existence is answered, and the two costs are compared, on the linked pages. What remains is a method that finds a fair partition with the least cut length, and the analogues in higher dimensions, where one has to specify what takes the place of the perimeter.

## Sources

- [The Open Problems Project, problem 67](https://topp.openproblem.net/p67).
- [Convex fair partitions into an arbitrary number of pieces](https://doi.org/10.1016/j.aim.2026.110927).
