# The chain of prime colons when there are two minimal primes

In a commutative ring $R$ with $1\ne0$, let $I$ be a two-absorbing ideal. Suppose $I\ne\sqrt I=P\cap Q$, where $P$ and $Q$ are the two distinct nonzero prime ideals minimal over $I$. Write $B_x=(I:x)=\{r\in R:rx\in I\}$. For each $x\in\sqrt I\setminus I$, $B_x$ is a prime ideal containing both $P$ and $Q$. The family of these colons is linearly ordered by inclusion.

## Depends on

- [The two-absorbing condition on an ideal](element-test.md)
- [Radical of an ideal](../radical-of-ideal.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../radical-intersection-primes.md), for the elementwise definition of a prime ideal.
- [Ideal of a ring](../../ideal.md)

## Proof depends on

- [The two radical shapes and their product containments](radical-and-prime-products.md)
- [The two-absorbing condition on an ideal](element-test.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../radical-intersection-primes.md), for the elementwise definition of a prime ideal.

## Expansion

From $PQ\subseteq I$ and $x\in P\cap Q$, show that $xP$ and $xQ$ both lie in $I$. The remaining argument needs primality of each colon and the comparison by a sum of two radical elements; it does not assume the intersection $P\cap Q$ is prime.

## Related results

- [The short exact sequence from multiplication by a ring element](https://github.com/facebookresearch/atlas-lean/blob/5cc786c2cc48044a212cc87facbf4d3a18242608/graph/roadmap/RingTheory/commutative-rings/colon-ideals-and-ideal-quotients/exact-sequence-from-a-colon.md), for the underlying element-colon construction.

## Sources

- A. Badawi, [*On 2-absorbing ideals of commutative rings*](https://doi.org/10.1017/S0004972700039344), *Bulletin of the Australian Mathematical Society* 75 (2007), 417–429, §2, Theorem 2.6, pp. 420–421.
