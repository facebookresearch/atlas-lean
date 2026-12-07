# A quadratic lower bound for free unit-ball tangents

Without requiring pairwise disjointness, the worst-case number of free four-ball tangents among $n$ unit balls is at least quadratic in $n$. The lower bound is for distinct lines that touch four balls and miss all the others, under the general-position convention of the counting problem.

The construction described in TOPP 61 uses two families of overlapping pairs of unit balls. In each pair the two spherical boundaries meet in a circle, and the circles are arranged in a common plane. A line in that plane tangent to a circle of intersection is tangent to both associated balls. The construction uses tangents for pairs of circles drawn from the two different families; it does not assert that an arbitrary arrangement of such circle pairs gives a free line.

## Depends on

- [Free lines and four-ball tangents among unit balls](free-lines-among-unit-balls.md), including the convention for what is counted.

## Proof depends on

- [Projected disks describe free lines in a fixed direction](fixed-direction-projections-for-free-lines.md), for the distance and strict-avoidance tests when checking the candidate lines.

## Expansion

- Establish the two-sphere construction step: in the plane of the common circle, a tangent to that circle has distance $1$ from each sphere center. Use centers projected to the midpoint and the squared radius of the circle.
- Specify the separation and placements that give a quadratic collection of distinct free lines. Check strict avoidance of the other balls and justify that the counted tangencies are isolated and the construction can be made to satisfy general position. The disjoint-ball variant needs its own construction.

## Sources

- [The Open Problems Project, problem 61](https://topp.openproblem.net/p61), partial and related results (quadratic construction and discussion of the disjoint variant).
- P. K. Agarwal, B. Aronov, V. Koltun and M. Sharir, [*Lines Avoiding Unit Balls in Three Dimensions*](https://doi.org/10.1007/s00454-005-1166-2), *Discrete & Computational Geometry* 34 (2005), 231–250, §6(ii), p. 249 (quadratic lower bound and conjectured cubic order).
