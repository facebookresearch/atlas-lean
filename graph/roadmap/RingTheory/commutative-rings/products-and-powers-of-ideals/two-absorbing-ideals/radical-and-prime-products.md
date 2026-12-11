# The two radical shapes and their product containments

In a commutative ring $R$ with $1\ne0$, let $I$ be a two-absorbing ideal. There are two alternatives:

- $\sqrt I$ is a prime ideal $P$, and $P^2\subseteq I$.
- The minimal primes over $I$ are exactly two distinct ideals $P,Q$. Then $\sqrt I=P\cap Q$, with $PQ\subseteq I$ and $(\sqrt I)^2\subseteq I$.

These are ordinary ideal products and containments. They are necessary conditions here; this statement is not a converse.

## Depends on

- [The two-absorbing condition on an ideal](element-test.md)
- [Radical of an ideal](../radical-of-ideal.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../radical-intersection-primes.md), for the elementwise definition of a prime ideal.
- [Ideal of a ring](../../ideal.md)

## Proof depends on

- [A two-absorbing ideal has at most two minimal primes](minimal-prime-count.md)
- [Radical elements have square in a two-absorbing ideal](squares-in-the-radical.md)
- [Products across two distinct minimal primes over a two-absorbing ideal](products-across-minimal-primes.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../radical-intersection-primes.md)

## Expansion

Express the radical using the minimal primes, which requires that every prime containing $I$ contains a minimal one over $I$. To pass from individual squares to the ordinary ideal square, use the three factors $x,x+y,y$. For the mixed product also use the elements outside the intersection, as in Theorem 2.4.

## Related results

- [The symbolic power of a prime ideal](https://github.com/facebookresearch/atlas-lean/blob/6ad3f10ab014f0e1a3640e1126c5a621a31529c8/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/symbolic-powers-of-prime-ideals/symbolic-power.md), a different power operation on a prime ideal.
- [Frobenius power of an ideal](https://github.com/facebookresearch/atlas-lean/blob/de332b93c9601cd93b2de6bca7394449e81cf5dc/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/frobenius-powers-and-roots-of-ideals/bracket-power.md), which uses powers of individual elements in prime characteristic.

## Sources

- A. Badawi, [*On 2-absorbing ideals of commutative rings*](https://doi.org/10.1017/S0004972700039344), *Bulletin of the Australian Mathematical Society* 75 (2007), 417–429, §2, Theorem 2.4, pp. 419–420, both alternatives and their respective containments.
