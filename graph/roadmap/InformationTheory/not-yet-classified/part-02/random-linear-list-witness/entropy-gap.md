# Exponential failure bound with a strict entropy gap

For $n>0$, $k\le n$, and $L\ge1$, set $t=\lceil\log_q(L+1)\rceil$ over the $q$-element
field. Suppose $0\le\rho\le1-1/q$ and $e\le\rho n$. Write $H$ for the $q$-ary entropy at
$\rho$ in nats. If $t((n-k)\ln q-nH)\ge n(\ln q+\gamma)$ for $\gamma>0$, a uniformly drawn
dimension-$k$ code has list failure probability at most $\exp(-\gamma n)<1$. The strict slack
is essential for this exponential estimate; no decay at equality of the rate threshold is claimed.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.10, (7.28), p. 154. The exercise asks about (7.28) with normalized q-ary entropy. Here the stated strict gap, written using H in nats and ln q, gives the explicit failure probability exp(−γn); no exponential decay at equality is claimed.
