# Maximum number of ordered unit-distance pairs

Let $P$ be a set of $n$ distinct points of Euclidean $\mathbb R^d$, with $n\ge 0$ and $d\ge 1$. Put

$$
f_d(P)=\#\{(u,v)\in P\times P:\|u-v\|_2=1\},\qquad
f_d(n)=\max_{|P|=n}f_d(P).
$$

TOPP 39 asks for upper and lower bounds on $f_d(n)$, particularly when $d=2$ or $d=3$.

## Depends on

- [Ordered unit-distance pairs of a finite point set](../../../../part-03/number-of-pairs-at-the-diameter/unit-pair-count.md): the count $f_d(P)$.
- [Number of unit distances](../../../../part-01/distinct-and-unit-distances/unit-dist-num.md): this is the unordered count. Each unit-distance pair contributes two orientations to $f_d(P)$.

## Proof depends on

The question does not assume any particular bound.

## Bounds by dimension

The [planar upper bound](../../../../part-01/distinct-and-unit-distances/unit-distance-upper-bound.md) and [Zahl's upper bound in three dimensions](zahl-three-dimensional-unit-distance-bound.md) count unordered pairs. See also the [relation between ordered and unordered counts in the plane](../../../../part-01/distinct-and-unit-distances/ordered-and-unordered-unit-distance-counts.md).

In dimension four, see the [two-circle construction](../unit-distance-pairs-from-two-orthogonal-circles.md) and the [exact maximum for $n\ge5$](exact-ordered-unit-distance-maximum-in-four-dimensions.md). For each fixed $d\ge4$, see the [leading term of $f_d(n)$](leading-term-in-four-or-more-dimensions.md).

TOPP 39 also asks for the [minimum number of distinct distances](../minimum-distinct-distances-bounds/minimum-number-of-distinct-distances.md), a count of values rather than pairs.

## Sources

- [The Open Problems Project, problem 39](https://topp.openproblem.net/p39), Statement and Partial and Related Results.
