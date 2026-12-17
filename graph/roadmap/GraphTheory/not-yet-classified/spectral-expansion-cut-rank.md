# Cut-rank bounds for spectral expanders of positive degree

Let $G$ be a simple $d$-regular graph on $n$ vertices with $d>0$. Suppose that on mean-zero
real functions the normalized adjacency operator has Euclidean operator norm at most $\mu\ge0$.
For a set $S$ of size $s$, let $N(S)$ consist of all vertices adjacent to some vertex of $S$,
whether or not they lie in $S$. Then $|N(S)|\ge sn/(s+\mu^2(n-s))$, with a zero quotient when the
denominator is zero. Over any field, the rank $r$ of the adjacency submatrix with rows in $S$
and columns outside $S$ satisfies $(1-\mu^2)s(n-s)\le dr(s+\mu^2(n-s))$.
If $d=7$, $\mu\le 7/10$ and $n/3\le s\le 2n/3$, then $r\ge n/41$.

## Sources

- D. A. Spielman, *Properties of Expanders*, [§10.3, Theorem 10.3.1, p. 10-4](https://www.cs.yale.edu/homes/spielman/561/2009/lect10-09.pdf#page=4), states Tanner's neighbourhood bound for a regular graph that spectrally approximates the scaled complete graph. The case of a zero denominator and the two cut-rank bounds over arbitrary fields are not stated there and are proved here.
