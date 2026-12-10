# The failed Fano classification of weighted great circles

Let $A$ and $B$ be finite disjoint nonempty sets of red and blue great circles on a unit sphere $S$, with $|A|\ge 3$. Suppose the ordinary vertices of $A\cup B$ (points on exactly two of its circles) are precisely the intersections of pairs of distinct red circles. Assign each circle a positive weight such that the weights of the circles through each vertex of $A\cup B$ sum to $1$. Then $A\cup B$ is the sphere-dual of a failed Fano configuration, and $A$ consists exactly of the circles of weight $1/2$.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)
- [Sphere-dual of a failed Fano configuration](sphere-dual-failed-fano-configuration.md)

## Proof depends on

- [Weight bounds for red and blue great circles](weight-bounds-for-red-and-blue-great-circles.md), for the color classes and the lower bound on the number of blue circles.
- [Intersections on blue circles are vertices of the blue arrangement](blue-circles-cross-only-at-blue-vertices.md)
- [The blue great-circle arrangement has no digons](no-digons-in-the-blue-arrangement.md)
- [Euler charge of a spherical great-circle arrangement](euler-charge-in-great-circle-arrangements.md), for initial total charge $-6$.
- [Quadrangle criterion for the dual of the failed Fano configuration](failed-fano-quadrangle-criterion.md)
- [A blue triangle borders at most one bad two-diagonal quadrangle](blue-triangles-at-most-one-bad-quadrangle.md), for the case outside the failed Fano configuration.
- [Local discharging of the blue arrangement, Steps 1–3](blue-arrangement-discharge-through-step-three.md)
- [Final charge transfer in the blue arrangement](blue-arrangement-final-charge-transfer.md)

## Proof sketch

The weight bounds first identify the red circles and ensure that there are at least two blue circles. In the nonexceptional case the quadrangle criterion and one-neighbour bound apply. A bad triangle is adjacent to at least one bad $2$-quadrangle by definition, so the one-neighbour bound gives exactly one. Apply Steps 1–3 in the blue arrangement, which has no digons, then Step 4 to make all face and crossing-point charges nonnegative. Each transfer redistributes charge without changing its sum. The resulting nonnegative total contradicts the Euler charge of $-6$, excluding the nonexceptional case.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, Theorem 3 and Fig. 3 (p. 6); proof in §2 (pp. 6–14), including the conclusion after Step 4 (p. 13).
