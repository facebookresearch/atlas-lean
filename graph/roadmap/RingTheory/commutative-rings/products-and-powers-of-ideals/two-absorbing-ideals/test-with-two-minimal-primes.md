# Two colon criteria when the radical has two minimal primes

Let $R$ be a commutative ring with $1\ne0$ and $0\ne I\subsetneq R$ an ideal. Suppose $I\ne\sqrt I=P\cap Q$ for distinct nonzero prime ideals $P,Q$ minimal over $I$. Write $B_x=(I:x)=\{r\in R:rx\in I\}$. The following are equivalent:

1. $I$ is two-absorbing.
2. $PQ\subseteq I$ and $B_x$ is prime for every $x\in (P\cap Q)\setminus I$.
3. $B_x$ is prime for every $x\in (P\cup Q)\setminus I$.

The intersection test includes a separate product-containment hypothesis. The union test does not.

## Depends on

- [The two-absorbing condition on an ideal](element-test.md)
- [Radical of an ideal](../radical-of-ideal.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../radical-intersection-primes.md), for the elementwise definition of a prime ideal.
- [Ideal of a ring](../../ideal.md)

## Proof depends on

- [The two radical shapes and their product containments](radical-and-prime-products.md)
- [The chain of prime colons when there are two minimal primes](colons-over-two-primes.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../radical-intersection-primes.md), for the elementwise definition of a prime ideal.
- [The two-absorbing condition on an ideal](element-test.md)

## Expansion

Prove the change from the intersection to the union by identifying the colon for an element in just one of the primes, using the product containment. Then apply the union test to a factor in a triple whose product lies in $I$.

## Sources

- A. Badawi, [*On 2-absorbing ideals of commutative rings*](https://doi.org/10.1017/S0004972700039344), *Bulletin of the Australian Mathematical Society* 75 (2007), 417–429, §2, Theorem 2.9, pp. 421–422, including condition (3) on p. 422.
