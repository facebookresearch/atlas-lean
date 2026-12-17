# Maximum number of ordered unit-distance pairs

Let $P$ be a set of $n$ distinct points of Euclidean $\mathbb R^d$, with $n\ge 0$ and $d\ge 1$. Put

$$
f_d(P)=\#\{(u,v)\in P\times P:\|u-v\|_2=1\},\qquad
f_d(n)=\max_{|P|=n}f_d(P).
$$

TOPP 39 asks for upper and lower bounds on $f_d(n)$, particularly when $d=2$ or $d=3$.

## Depends on

- [Number of unit distances](../../../../part-01/distinct-and-unit-distances/unit-dist-num.md): this is the unordered count. Each unit-distance pair contributes two orientations to $f_d(P)$.

## Proof depends on

The question does not assume any particular bound.

## Expansion

The [bounds by dimension](README.md) separate the planar and three-dimensional upper bounds from the quadratic construction in dimension four. For each fixed $d\ge4$, the [leading term](leading-term-in-four-or-more-dimensions.md) is known. In dimension four, the [exact value for $n\ge5$](exact-ordered-unit-distance-maximum-in-four-dimensions.md) is known as well. Keep the remaining work on dimensions two and three separate: a bound in one dimension does not determine the maximum in another, and counting distinct distances instead of unit pairs changes the problem.

## Sources

- [The Open Problems Project, problem 39](https://topp.openproblem.net/p39), Statement and Partial and Related Results.
