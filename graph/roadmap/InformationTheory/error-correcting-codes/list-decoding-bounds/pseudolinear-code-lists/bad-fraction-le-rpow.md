# Entropy specialization of the pseudolinear list bound

Choose one column in $F^r$ for each of $M>0$ ordinary labels, over a finite field $F$ of size
$q$ with decidable equality. An extra label always encodes to zero. Fix $L\ge1$ and assume
every $L$ distinct ordinary columns are linearly independent. For block length $n$,
$0\le\rho\le1-1/q$ and real $g$, suppose $\log_q M\le n(1-H_q(\rho)-1/L-g)$, with $H_q$ the
base-$q$ entropy function. Under a uniform $n$-by-$r$ matrix the probability of more than $L$
labels in any radius-$\lfloor\rho n\rfloor$ ball is at most $q^{-gnL}$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.11(3), p. 154 asks for near-capacity list decoding for sufficiently large lengths. Here an upper bound on $\log_q M/n$ for supplied columns gives failure at most $q^{-gnL}$, exponentially small when $g>0$; this is not the printed rate inequality.
