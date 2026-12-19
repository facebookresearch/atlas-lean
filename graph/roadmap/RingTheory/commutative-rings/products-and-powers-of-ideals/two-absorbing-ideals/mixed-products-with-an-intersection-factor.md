# Mixed products with one factor in both minimal primes

**Lemma (Badawi, proof of Theorem 2.4).** Let $I$ be a two-absorbing ideal of a commutative ring $R$ with $1\ne0$, and suppose that $P$ and $Q$ are its two distinct minimal primes. If $z\in P\cap Q$ and $t\in Q\setminus P$, then $zt\in I$.

## Depends on

- [The two-absorbing condition on an ideal](element-test.md)
- [Prime ideal of a commutative ring](../../prime-ideals-and-radicals/prime-ideal.md)

## Proof depends on

- [Products across two distinct minimal primes over a two-absorbing ideal](products-across-minimal-primes.md)

## Proof

Since $P$ and $Q$ are distinct minimal primes over $I$, choose $u\in P\setminus Q$. Adding $z$ keeps $u+z$ in $P\setminus Q$: it lies in $P$, and if it lay in $Q$ then so would $u$. Applying the cross-product result to $u,t$ and to $u+z,t$ gives $ut,(u+z)t\in I$. Subtracting gives $zt\in I$.

## Sources

- A. Badawi, [*On 2-absorbing ideals of commutative rings*](https://doi.org/10.1017/S0004972700039344), *Bulletin of the Australian Mathematical Society* 75 (2007), 417–429, §2, proof of Theorem 2.4, p. 420, the case of one factor in the radical and one in $P_2\setminus P_1$.
