# Total initial charge in the blue arrangement

Let $A$ and $B$ be finite disjoint sets of red and blue great circles on a unit
sphere, with $|A|\ge 3$ and $|B|\ge 2$. The ordinary vertices of $A\cup B$ (points
on exactly two of its circles) are precisely the intersection points of pairs
of distinct circles of $A$. Each circle has a positive weight and the weights
of all circles through each vertex of $A\cup B$ sum to $1$.

In the arrangement of the blue circles alone, for each integer $k\ge 2$, let
$f_k$ be the number of faces with $k$ boundary edges and $t_k$ the number of
crossing points of exactly $k$ blue circles. Then

$$\sum_{k\ge 2}(k-3)f_k+\sum_{k\ge 2}(k-3)t_k+6=0.$$

Thus the overall initial charge is $-6$: a face of size $k$ and a crossing
point of exactly $k$ blue circles each have initial charge $k-3$. The
[charge transfers](blue-arrangement-charge-transfers.md) use this initial assignment.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)

## Proof depends on

- [Face-side count for a spherical drawing](face-side-count-for-spherical-drawings.md)
- [Sum of the weighted degrees](../../../../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/sum-weighted-degree.md), with unit edge weights.
- [Euler's formula for graphs drawn on the sphere](euler-formula-for-sphere-graphs.md)

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, publisher's version. Theorem 3 (p. 6) gives the red–blue incidence and weight hypotheses. In §2 (pp. 6–7), the authors name the colours and define $f_k$, $t_k$ and the initial charges; they state the charge equation on p. 7 and attribute it to Euler's formula without giving the two edge counts separately.
