# Ordered unit distances by dimension

[TOPP 39](https://topp.openproblem.net/p39) asks how large the ordered unit-distance count can be in $\mathbb R^d$, especially for $d=2$ and $d=3$. This is the maximization part of the problem. The [minimum number of distinct distances](../minimum-distinct-distances-bounds/minimum-number-of-distinct-distances.md) is a separate problem: it counts distance values, not pairs at one specified distance.

- [Maximum number of ordered unit-distance pairs](maximum-ordered-unit-distance-pairs.md)
- [Leading term for ordered unit-distance pairs in four or more dimensions](leading-term-in-four-or-more-dimensions.md)
- [Exact maximum of ordered unit-distance pairs in four dimensions](exact-ordered-unit-distance-maximum-in-four-dimensions.md)
- [Zahl's upper bound for unit distances in three dimensions](zahl-three-dimensional-unit-distance-bound.md)
- [Sharp unit-distance count on a circle of radius one over square root of two](unit-distances-on-a-square-radius-circle.md)
- [Four-dimensional unit-distance construction for multiples of eight](four-dimensional-unit-distance-squares.md)

## Counting and the dimension parameter

For a fixed set $P$ of $n$ distinct points, each unordered unit pair contributes exactly $(u,v)$ and $(v,u)$ to the ordered count, with no diagonal contribution. Thus the ordered maximum is twice the unordered maximum, not twice the number of different distances. For every $n\ge0$ and $d\ge1$, the family of $n$-point sets is nonempty and the possible counts are integers between $0$ and $n(n-1)$, so a maximum exists. Embedding by a zero coordinate preserves all the distances and shows that the maximum does not decrease when the dimension is increased.

## Upper bounds in dimensions two and three

TOPP 39 (12 February 2002, “Partial and Related Results”) gives $f_2(n)=O(n^{4/3})$, citing Spencer, Szemerédi and Trotter (1984), among others. See the [unordered planar bound](../../../../part-01/distinct-and-unit-distances/unit-distance-upper-bound.md) and, in dimension four, the [two-circle construction](../unit-distance-pairs-from-two-orthogonal-circles.md).

The same TOPP entry records the historical three-dimensional estimates $O(n^{5/3})$ and $\Omega(n^{4/3}\log\log n)$ in that section. [Zahl's published three-dimensional theorem](zahl-three-dimensional-unit-distance-bound.md) instead gives an upper bound $O_\varepsilon(n^{295/197+\varepsilon})$ for every fixed $\varepsilon>0$. Doubling the count changes its constant, not the exponent or the allowed $\varepsilon$. This is not a statement with $\varepsilon=0$, nor an exact value of the maximum.

## A quadratic construction in dimension four

The [two-circle construction](../unit-distance-pairs-from-two-orthogonal-circles.md) places $\lfloor n/2\rfloor$ and $\lceil n/2\rceil$ points on two circles of radius $1/\sqrt{2}$ in orthogonal coordinate planes with a common center. The squared distance across the circles is $1/2+1/2=1$. The complete bipartite set of cross pairs supplies $2\lfloor n/2\rfloor\lceil n/2\rceil$ ordered pairs; no claim about pairs within either circle is needed. This example in $\mathbb R^4$ also embeds into every $\mathbb R^d$ with $d\ge4$. Together with the trivial ordered upper bound $n(n-1)$, it gives quadratic order of growth in those dimensions, not the exact maximum. See separately the [leading term for each fixed dimension $d\ge4$](leading-term-in-four-or-more-dimensions.md) and the [exact four-dimensional maximum](exact-ordered-unit-distance-maximum-in-four-dimensions.md).
