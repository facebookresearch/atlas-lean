# Strip colourings without monochromatic copies of a triangle

Let $T$ be a triangle in the plane, and let $\alpha$ be its smallest angle. Its *copies* are its images under [rigid motions](../../part-01/platonic-solids-and-regular-polytopes/isom.md) of the plane.

1. Let $m \ge 3$ be an integer with $\sin\alpha \ge \frac1{m-1}$, and let $h$ be the smallest altitude of $T$. Give the point $(x, y)$ the colour $\lfloor y/h \rfloor \bmod m$. Then no copy of $T$ has three vertices of the same colour.
2. If $T$ is equilateral, then this holds already for $m = 2$.

So for every triangle whose angles are all at least $30^\circ$ the plane has a colouring with three colours in which no copy of $T$ is monochromatic. This is a part of the [question for all triangles](avoiding-monochromatic-copies-of-a-fixed-triangle.md). For smaller angles the first item gives more than three colours.

## Depends on

- [Rigid motions](../../part-01/platonic-solids-and-regular-polytopes/isom.md)

## Proof depends on

None.

## Expansion

First compare the two items with the cited places. A good expansion separates the fact that the width of a triangle in every direction is at least its smallest altitude from the comparison of the side lengths with the distance of two strips of the same colour.

## Related topics

- [Euclidean Ramsey configurations](../../../../Combinatorics/ramsey-theory/structural-ramsey/is-euclidean-ramsey.md)

## Sources

- O. Aichholzer and D. Perz, *Triangles in the colored Euclidean plane*, 35th European Workshop on Computational Geometry (EuroCG 2019), extended abstract 10, Section 3, Theorem 3.1, p. 10:6, with Lemma 2.2, pp. 10:3–10:4 (not read; unverified), for the first item with $3\le m\le6$. The statement for every $m\ge3$ and its proof are derived here.
- P. Erdős, R. L. Graham, P. Montgomery, B. L. Rothschild, J. Spencer and E. G. Straus, *Euclidean Ramsey theorems. I*, Journal of Combinatorial Theory, Series A 14 (1973), 341–363, Section I, p. 342 (not read; unverified), for the second item.
