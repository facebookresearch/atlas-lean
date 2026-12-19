# Testing two absorption on products of three ideals

Let $R$ be a commutative ring with $1\ne0$ and $0\ne I\subsetneq R$ an ideal. The ideal $I$ is two-absorbing if and only if the following condition holds for **all** ideals $A,B,C$ of $R$:

$$ABC\subseteq I\quad\Longrightarrow\quad AB\subseteq I\ \lor\ AC\subseteq I\ \lor\ BC\subseteq I.$$

The conclusion places an entire pairwise ideal product in $I$. It is not just a choice of a pair for each triple of elements.

## Depends on

- [The two-absorbing condition on an ideal](element-test.md)
- [Ideal of a ring](../../ideal.md)

## Proof depends on

- [The radical of an ideal is the intersection of the prime ideals containing it](../radical-intersection-primes.md)
- [The two radical shapes and their product containments](radical-and-prime-products.md)
- [The chain of prime colons when the radical is prime](colons-over-one-prime.md)
- [The chain of prime colons when there are two minimal primes](colons-over-two-primes.md)
- [A colon criterion for two absorption with prime radical](test-with-prime-radical.md)
- [Two colon criteria when the radical has two minimal primes](test-with-two-minimal-primes.md)
- [Prime ideal of a commutative ring](../../prime-ideals-and-radicals/prime-ideal.md)
- [Ideal of a ring](../../ideal.md)
- [Choosing a pair through a factor inside the radical](pair-through-factor-in-radical.md)

## Expansion

Principal ideals give the implication back to the elementwise test. For the nonradical case with prime radical, primality puts one factor inside the radical, so apply [Choosing a pair through a factor inside the radical](pair-through-factor-in-radical.md). With two minimal primes, use the mixed product containment if different factors lie in the two primes; otherwise one factor lies in both and the same lemma applies. Give the pair-containment argument for the radical case, which Badawi states without proof in §2, Theorem 2.13, p. 423.

## Sources

- A. Badawi, [*On 2-absorbing ideals of commutative rings*](https://doi.org/10.1017/S0004972700039344), *Bulletin of the Australian Mathematical Society* 75 (2007), 417–429, §2, Theorem 2.13, p. 423.
