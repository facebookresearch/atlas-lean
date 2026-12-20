# Sharp Jensen–Shannon bounds at fixed total variation

For two probability masses $p,q$
on a finite alphabet, let $t=\frac12\sum_i|p_i-q_i|$ and let $J$ be the sum in nats of their
KL divergences to the midpoint law. Put $F(t)=(1+t)\log(1+t)+(1-t)\log(1-t)$, with zero
logarithmic terms counted as zero. Then $F(t)\le J\le 2t\log 2$. For every $0\le t\le1$,
each endpoint is attained: the lower one by interchanging two binary probabilities and the
upper one by laws with one common atom and disjoint remaining mass.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §7.6, (7.39), p. 133, gives the sharp bounds with the sum normalization in (7.8), p. 117. This formalization verifies the displayed binary and three-point witnesses for every total variation in $[0,1]$. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
