# Fractional-order soft covering for a finite random codebook

Fix a law $p$ on a finite nonempty input alphabet and strictly positive channel rows $W_x$
on a finite nonempty output alphabet. Draw $N\ge1$ inputs independently from $p$ and average
their output rows to obtain $Q_C$. With $q=\sum_x p_x W_x$ and $0\lt t\le1$, the expected KL
divergence $E D(Q_C\Vert q)$ is at most $\log(1+M_t/N^t)/t$, where
$M_t=\sum_{x,y}p_xW_x(y)(W_x(y)/q_y)^t$. Thus any Rényi order $1+t$ up to two can be used;
the estimate is for the sampled codebook itself, not just an existential construction.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §25.4, Theorem 25.9, (25.27), pp. 504–505, for positive finite rows. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
