# The chain of prime colons when the radical is prime

In a commutative ring $R$ with $1\ne0$, let $I$ be a two-absorbing ideal. Assume $I\ne\sqrt I=P$, where $P$ is prime. Write $B_x=(I:x)=\{r\in R:rx\in I\}$. For every $x\in P\setminus I$, the ideal $B_x$ is prime and contains $P$. For any two such elements $x,y$, the ideals $B_x$ and $B_y$ are comparable by inclusion; they need not be declared equal.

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

Use the containment of the square of the radical to put $P$ inside each colon. Prove primality with the three-factor test. The comparability argument uses a multiplier belonging to one colon but not the other and applies the condition to a product involving $x+y$.

## Related results

- [The short exact sequence from multiplication by a ring element](https://github.com/facebookresearch/atlas-lean/blob/5cc786c2cc48044a212cc87facbf4d3a18242608/graph/roadmap/RingTheory/commutative-rings/colon-ideals-and-ideal-quotients/exact-sequence-from-a-colon.md), for multiplication modulo an ideal and the colon by one element.

## Sources

- A. Badawi, [*On 2-absorbing ideals of commutative rings*](https://doi.org/10.1017/S0004972700039344), *Bulletin of the Australian Mathematical Society* 75 (2007), 417–429, §2, Theorem 2.5 and proof, p. 420.
