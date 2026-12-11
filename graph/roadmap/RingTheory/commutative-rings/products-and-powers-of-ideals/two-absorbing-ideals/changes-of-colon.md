# Colons after scaling and combining radical elements

In a commutative ring $R$ with $1\ne0$, let $I$ be a two-absorbing ideal. Suppose $I\ne\sqrt I$. Write $B_x=(I:x)=\{r\in R:rx\in I\}$. If $x\in\sqrt I\setminus I$ and $a\in R$ satisfies $ax\notin I$, then $B_{ax}=B_x$. If $x,y\in\sqrt I\setminus I$ have $B_x\subsetneq B_y$, then for any $a,b\in R$ with $ab\notin B_x$ one has

$$B_{ax+by}=B_x.$$

In particular $B_{x+y}=B_x$ under that strict inclusion.

## Depends on

- [The two-absorbing condition on an ideal](element-test.md)
- [Radical of an ideal](../radical-of-ideal.md)
- [Ideal of a ring](../../ideal.md)

## Proof depends on

- [The two radical shapes and their product containments](radical-and-prime-products.md)
- [The chain of prime colons when the radical is prime](colons-over-one-prime.md)
- [The chain of prime colons when there are two minimal primes](colons-over-two-primes.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../radical-intersection-primes.md), for the elementwise definition of a prime ideal.

## Expansion

Use primality for the scaling assertion. For the second assertion compare the colons along the inclusion chain, testing a multiplier outside the smaller colon. Keep the strictness hypothesis and the condition on the product of the two scalars.

## Sources

- A. Badawi, [*On 2-absorbing ideals of commutative rings*](https://doi.org/10.1017/S0004972700039344), *Bulletin of the Australian Mathematical Society* 75 (2007), 417–429, §2, Theorem 2.10, p. 422, parts (1) and (2).
