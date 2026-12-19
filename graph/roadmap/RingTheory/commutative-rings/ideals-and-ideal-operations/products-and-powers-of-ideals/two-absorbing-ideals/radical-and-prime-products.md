# The two radical shapes and their product containments

In a commutative ring $R$ with $1\ne0$, let $I$ be a two-absorbing ideal. There are two alternatives:

- $\sqrt I$ is a prime ideal $P$, and $P^2\subseteq I$.
- The minimal primes over $I$ are exactly two distinct ideals $P,Q$. Then $\sqrt I=P\cap Q$, with $PQ\subseteq I$ and $(\sqrt I)^2\subseteq I$.

These are ordinary ideal products and containments. They are necessary conditions here; this statement is not a converse.

## Depends on

- [The two-absorbing condition on an ideal](element-test.md)
- [Radical of an ideal](../radical-of-ideal.md)
- [Prime ideal of a commutative ring](../../prime-ideals-and-radicals/prime-ideal.md)
- [Ideal of a ring](../../ideal.md)

## Proof depends on

- [A two-absorbing ideal has at most two minimal primes](minimal-prime-count.md)
- [Radical elements have square in a two-absorbing ideal](squares-in-the-radical.md)
- [Products across two distinct minimal primes over a two-absorbing ideal](products-across-minimal-primes.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../radical-intersection-primes.md)
- [Mixed products with one factor in both minimal primes](mixed-products-with-an-intersection-factor.md)

## Expansion


For the mixed product, the cross-product lemma handles factors in opposite set differences. The intersection-factor lemma handles a factor in $P\cap Q$ paired with one in $Q\setminus P$, or in $P\setminus Q$ after interchanging the primes. The remaining steps are to justify that every prime containing $I$ contains a minimal prime over $I$, and to use the three factors $x,x+y,y$ to pass from individual radical-element squares to products of two radical elements. The latter also handles the mixed-product case in which both factors belong to $P\cap Q$.

## Related results

- [The symbolic power of a prime ideal](../symbolic-powers-of-prime-ideals/symbolic-power.md), a different power operation on a prime ideal.
- [Frobenius power of an ideal](../frobenius-powers-and-roots-of-ideals/bracket-power.md), which uses powers of individual elements in prime characteristic.

## Sources

- A. Badawi, [*On 2-absorbing ideals of commutative rings*](https://doi.org/10.1017/S0004972700039344), *Bulletin of the Australian Mathematical Society* 75 (2007), 417–429, §2, Theorem 2.4, pp. 419–420, both alternatives and their respective containments.
