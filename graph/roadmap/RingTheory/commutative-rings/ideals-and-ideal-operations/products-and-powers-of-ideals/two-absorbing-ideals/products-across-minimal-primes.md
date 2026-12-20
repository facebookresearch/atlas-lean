# Products across two distinct minimal primes over a two-absorbing ideal

Let $R$ be a commutative ring with identity $1\ne 0$, and let $I$ be a nonzero proper two-absorbing ideal of $R$. Let $P$ and $Q$ be distinct prime ideals of $R$, each minimal under inclusion among the prime ideals containing $I$. For every $a\in P\setminus Q$ and every $b\in Q\setminus P$, one has $ab\in I$.

## Depends on

- [The two-absorbing condition on an ideal](element-test.md)
- [Prime ideal of a commutative ring](../../prime-ideals-and-radicals/prime-ideal.md)

## Proof depends on

- [Power witnesses characterize minimal primes over an ideal](minimal-prime-power-witness.md)
- [Reducing a power witness to exponent one outside a prime](reduce-power-witness.md)
- [The two-absorbing condition on an ideal](element-test.md)
- [Prime ideal of a commutative ring](../../prime-ideals-and-radicals/prime-ideal.md)

## Remarks

Minimality gives $s\in R\setminus P$ and $t\in R\setminus Q$ such that $sa^n\in I$ and $tb^m\in I$ for positive integers $n,m$. Since $a\notin Q$ and $b\notin P$, the power witnesses reduce to $sa\in I$ and $tb\in I$. Primality of $Q$ then gives $s\in Q$, and primality of $P$ gives $t\in P$.

It follows that $s+t$ is outside both $P$ and $Q$. The triple product $(s+t)ab=b(sa)+a(tb)$ belongs to $I$, but $(s+t)a\notin Q$ and $(s+t)b\notin P$, so neither of those pairwise products belongs to $I$. The two-absorbing condition therefore gives $ab\in I$.

## Sources

- A. Badawi, [*On 2-absorbing ideals of commutative rings*](https://doi.org/10.1017/S0004972700039344), *Bulletin of the Australian Mathematical Society* 75 (2007), 417–429, §2, proof of Theorem 2.3, p. 419, the product assertion before the third prime is introduced. The definition of a two-absorbing ideal is on p. 418.
