# Mean bound for squarefree divisors with small prime factors

For a positive integer $n$ and a real number $Q\ge 3$, let $w_Q(n)$ count the distinct primes at most $Q$ dividing $n$. In particular $w_Q(1)=0$. The number of squarefree positive divisors of $n$ with all prime factors at most $Q$ is $2^{w_Q(n)}$, including the divisor $1$.

There is an absolute constant $C>0$ such that for every real $Q\ge 3$ and every positive integer $x$,

$$
\sum_{n=1}^{x}2^{w_Q(n)} < C x\log Q.
$$

## Proof depends on

- [Two-sided explicit Mertens bound](../prime-number-theorem/explicit-mertens-type-prime-sum-estimates/log-log-add-le-sum-inv-primes-le.md): the upper estimate for the sum of $1/p$ over primes $p\le Q$.

## Sources

- R. Ahlswede, L. H. Khachatrian and A. Sárközy, *On the density of primitive sets*, J. Number Theory 109 (2004), 319–361, author copy, [§5, definition of $w_Q$ and Lemmas 2–3, pp. 18–19](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/178.pdf#page=18).
