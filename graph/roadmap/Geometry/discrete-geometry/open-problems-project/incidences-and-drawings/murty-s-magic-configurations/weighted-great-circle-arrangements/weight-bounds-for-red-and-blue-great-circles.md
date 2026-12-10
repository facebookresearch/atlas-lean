# Weight bounds for red and blue great circles

Let $A$ and $B$ be finite disjoint nonempty sets of red and blue great circles on a unit sphere, with $|A|\ge 3$. Suppose the ordinary vertices of $A\cup B$ (points on exactly two of its circles) are precisely the intersections of pairs of distinct red circles. Assign each circle a positive weight $W$, with the weights through each vertex of $A\cup B$ summing to $1$. Then every red circle has weight $1/2$, every blue circle has weight strictly below $1/2$, and $B$ has at least two circles.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)

## Proof depends on

- [Intersections on blue circles are vertices of the blue arrangement](blue-circles-cross-only-at-blue-vertices.md), which supplies another blue circle at every red–blue intersection.

## Proof sketch

The weights of any pair of red circles sum to $1$ at their ordinary intersection. Applying this to the three pairs of three distinct red circles forces their weights to be $1/2$, and the same pair equations apply to every other red circle. A blue circle meets a red circle at a point shared with another blue circle. The red weight there is $1/2$, and the other blue circle has positive weight, so the first blue weight is less than $1/2$. In particular, the blue set cannot consist of just one circle.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, Theorem 3 (p. 6) for the hypotheses and §2 (p. 6, first paragraph; p. 7, observation after the charge equation) for the weight bounds and the blue intersection observation. The latter excludes a single blue circle because it must meet a red circle.
