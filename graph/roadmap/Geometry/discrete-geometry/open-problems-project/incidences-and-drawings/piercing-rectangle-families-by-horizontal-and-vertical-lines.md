# Piercing rectangle families by horizontal and vertical lines

**Question as posed (TOPP 74).** Call two axis-parallel rectangles independent when their horizontal projections are disjoint and their vertical projections are also disjoint; this is more than disjointness of the rectangles in the plane. For every family with no $m$ pairwise independent members, what is the smallest guaranteed number of horizontal or vertical lines that together meet every rectangle?

For finite families of closed rectangles the answer is as follows. For $m \ge 1$ let $p(m)$ be the least number $p$ such that every finite family of sets
$I \times J$, with nonempty compact intervals $I$ and $J$, in which no $m$ members are pairwise independent, is met by some $p$ lines, each horizontal or vertical. Then

$$
p(m) = 2(m - 1) .
$$

Every such family is met by at most $m - 1$ vertical and at most $m - 1$ horizontal lines.

## Depends on

- [Axis-aligned rectangle](../../../differential-geometry/curves-and-surfaces/plane-and-space-curves/inscribed-rectangle-problem/axis-aligned-rectangle-corners.md): the projected intervals have endpoints given by opposite corners.

## Proof depends on

- [Transversals of separated 2-intervals](../../../convex-geometry/combinatorial-convexity/transversals-of-separated-2-intervals.md), for the upper bound
- [Families of rectangles that need twice as many lines as they have independent members](../../../convex-geometry/combinatorial-convexity/rectangles-that-need-two-lines-for-each-independent-one.md), for the lower bound

## Expansion

A good expansion adds the case of infinite families of compact rectangles, by a compactness argument.

## Sources

- [The Open Problems Project, problem 74](https://topp.openproblem.net/p74).
- T. Kaiser, [Transversals of d-Intervals](https://doi.org/10.1007/PL00009315), Theorem 1.1 (Tardos) and Theorem 1.4 with $d=2$, pp. 196–197.
- The same entry, section Status (not read; unverified), for the value $2(m - 1)$ and for the family that needs so many lines.
- G. Tardos, Transversals of 2-intervals, a topological approach, *Combinatorica* 15(1) (1995), 123–134, Theorem 1.2 (not read; unverified), for the upper bound.
- G. Károlyi and G. Tardos, On point covers of multiple intervals and axis-parallel rectangles, *Combinatorica* 16(2) (1996), 213–222, Theorem 2.6 (not read; unverified), for the lower bound.
- The proofs given with this page are derived here.
