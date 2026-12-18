# Losing pairs for an integer color modulus

Let $b$ be an integer at least two, and let $x\le y$ be nonnegative integer heap sizes.
Color exactly the positive multiples of $b$ red. A player can reduce one heap, or both heaps
when neither starting height is red; no move loses. Besides the empty pair, the losing pairs
are $x=bn+t$, $y=b((b-1)n+t)$, with integers $n\ge0$ and $1\le t\lt b$. The natural difference
in this expression is $\max(b-1,0)$, which is $b-1$ in the stated range.

## Sources

- Michael Fisher and Urban Larsson, [*Chromatic Nim finds a game for your solution*](https://arxiv.org/pdf/1601.03034v2), arXiv:1601.03034v2, 25 February 2016, §3, Theorem 2, formula (3).
