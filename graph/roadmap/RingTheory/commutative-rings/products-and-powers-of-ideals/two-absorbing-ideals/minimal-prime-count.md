# A two-absorbing ideal has at most two minimal primes

In a commutative ring $R$ with $1\ne0$, let $I$ be a two-absorbing ideal. At most two prime ideals are minimal under inclusion among the prime ideals of $R$ containing $I$. This bounds the number of **minimal** primes, not all primes above $I$.

## Depends on

- [The two-absorbing condition on an ideal](element-test.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../radical-intersection-primes.md), for the elementwise definition of a prime ideal.

## Proof depends on

- [Products across two distinct minimal primes over a two-absorbing ideal](products-across-minimal-primes.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../radical-intersection-primes.md), for the elementwise definition of a prime ideal.

## Expansion

A third minimal prime would allow a choice in each of the first two primes outside the other two. Supply this finite prime-avoidance step for incomparable primes and use the product relation across the first two. The third prime cannot contain that product while missing both factors.

## Related results

- [The radical of an ideal localized at a minimal prime over it](https://github.com/facebookresearch/atlas-lean/blob/69cd36c8d822d26689935d89a26b938f99672b34/graph/roadmap/RingTheory/commutative-rings/minimal-primes-and-total-fractions/localized-radical.md), for minimal primes over an ideal without the two-absorbing hypothesis.

## Sources

- A. Badawi, [*On 2-absorbing ideals of commutative rings*](https://doi.org/10.1017/S0004972700039344), *Bulletin of the Australian Mathematical Society* 75 (2007), 417–429, §2, Theorem 2.3 and the final prime-avoidance argument in its proof, p. 419.
