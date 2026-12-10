# Index at least three except at points of order two

Let $P$ be a finite set of points in $\mathbb{RP}^2$, not all on a single projective line. Write $S$ for the set of projective lines determined by pairs of distinct points of $P$. For $p\in P$, if the order of $p$ is not two, then $I(p)\ge 3$. An ordinary line of $P$ contains exactly two points of $P$. The order of $p$ is the number of ordinary lines of $P$ through $p$. The index $I(p)$ of $p$ is the sum of its order and the number of its neighbours that are ordinary lines. A line is a neighbour of $p$ if it contains a boundary edge of the component containing $p$ after removing all lines of $S$ that avoid $p$; if only one line avoids $p$, it is the only neighbour.

## Depends on

- [The ordinary-line index of a point](kelly-moser-ordinary-line-index.md)

## Proof depends on

- [At least three neighbours outside a near-pencil](kelly-moser-three-neighbours.md)
- [All neighbours of an order-zero point are ordinary](kelly-moser-order-zero-neighbours.md)

## Expansion

Link the near-pencil check and the separation step in the order-one case of Theorem 3.3. Outside a near-pencil, order zero uses the three-neighbour bound and Theorem 3.1, and order at least three suffices by definition. At order one, the proof of Theorem 3.1 forces every nonordinary neighbour to contain the second point $p_1$ on the unique ordinary line through $p$. No three boundary lines of the residence are concurrent, so at most two neighbours are nonordinary. With exactly three neighbours, two nonordinary ones would meet at the vertex $p_1$ of the triangular residence. The separation argument applied to a point on a residence edge at $p_1$ then forces a second ordinary line through $p$, a contradiction.

Derived here, not stated by the cited sources: in a near-pencil, let $q$ be the centre and $L$ the line not through $q$. A point of $P$ off $L$ must be $q$, since its joins to two distinct points of $P$ on $L$ both pass through $q$. For $n\ge 4$, the point $q$ has order $n-1$. A point on $L$ has order one and its residence is an angular region bounded by two ordinary spokes from $q$, so its rank is two. For $n=3$ all three points have order two.

## Sources

- L. M. Kelly and W. O. J. Moser, [*On the Number of Ordinary Lines Determined by $n$ Points*](https://doi.org/10.4153/CJM-1958-024-6), Canad. J. Math. 10 (1958), 210–219, §1 (p. 210), §§2–3 (p. 211) and Theorem 3.3 (p. 212).
