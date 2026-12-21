# Equal singleton correlations bound a not-all-equal test

On the uniform Boolean cube of positive dimension $n$, let $f$ be a sign table with the
same parity correlation on every singleton coordinate. At each coordinate independently
choose a fair bit and one of the three query positions uniformly. Give the other two
positions the fair bit and flip it at the chosen position. Accept unless all three table
answers agree. Writing $M$ for the mean absolute sum of $n$ independent fair signs, the
acceptance probability is at most $7/9+2M^2/(9n)$. The table need not be monotone,
balanced, or invariant under coordinate permutations.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Corollary 2.59, p. 60, bounds winner probability by $7/9+2W^1/9$; Theorem 2.57 and Proposition 2.58 give asymptotic equal-singleton bounds. The finite bound in terms of the mean absolute sign sum for the NAE test of pp. 175–176 is proved here.
