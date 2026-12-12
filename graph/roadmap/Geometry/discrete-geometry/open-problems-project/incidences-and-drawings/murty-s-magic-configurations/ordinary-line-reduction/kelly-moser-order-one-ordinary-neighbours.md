# An order-one point outside a near-pencil has two ordinary neighbours

If the connecting lines of a noncollinear finite point set do not form a near-pencil, every point of order one has at least two ordinary neighbours.

**Lemma.** Let $P$ be a finite set of points in $\mathbb{RP}^2$, not all on a single projective line, and let $S$ be the set of projective lines determined by pairs of distinct points of $P$. Suppose $S$ is not a [near-pencil](kelly-moser-near-pencil.md). If $p\in P$ has [order](kelly-moser-ordinary-line-index.md) one, then at least two neighbours of $p$ are ordinary lines. Hence the rank of $p$ is at least two and its index satisfies $I(p)\ge 3$.

Let $p_1$ be the second point on the unique ordinary line through $p$. The source observes, by the separation argument in the proof of Theorem 3.1, that every nonordinary neighbour of $p$ passes through $p_1$. If $p$ has more than three neighbours, no three of them can have a common point, so at least two are ordinary. If $p$ has exactly three neighbours and two nonordinary neighbours $s_1,s_2$, both pass through $p_1$, making $p_1$ a vertex of the triangular residence of $p$. Choose a boundary point $x\in s_1$ and three points $p_1,p_2,p_3\in P\cap s_1$ so that $p_1$ and $p_2$ separate $x$ and $p_3$ on $s_1$. The same separation argument makes $pp_3$ a second ordinary line through $p$, contradicting that $p$ has order one.

## Depends on

- [The residence and neighbours of a point](kelly-moser-residence-and-neighbours.md)
- [Near-pencils of projective lines](kelly-moser-near-pencil.md)
- [The ordinary-line index of a point](kelly-moser-ordinary-line-index.md)

## Proof depends on

- [At least three neighbours outside a near-pencil](kelly-moser-three-neighbours.md)

## Expansion

Link the two geometric facts used in Case 2 of Theorem 3.3: the projective separation argument from the proof of Theorem 3.1, both when it forces every nonordinary neighbour through $p_1$ and when it produces the second ordinary line $pp_3$; and the fact that three neighbours of one point cannot have a common point.

## Sources

- L. M. Kelly and W. O. J. Moser, [*On the Number of Ordinary Lines Determined by $n$ Points*](https://doi.org/10.4153/CJM-1958-024-6), *Canad. J. Math.* 10 (1958), 210–219, the proof of Theorem 3.1 (pp. 211–212) and Case 2 of the proof of Theorem 3.3 (p. 212).
