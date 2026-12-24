# The prime union of the radical colons

Let $R$ be a commutative ring with $1\ne0$ and $I$ a nonzero proper two-absorbing ideal with $I\ne\sqrt I$. For $x\in R$ write $B_x=(I:x)=\{a\in R:ax\in I\}$. The set

$$
Q=\bigcup_{x\in\sqrt I\setminus I} B_x
$$

is a prime ideal of $R$ containing $I$.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [The two-absorbing condition on an ideal](element-test.md)
- [Radical of an ideal](../radical-of-ideal.md)
- [The colon of an ideal by an element](../../../../noetherian-and-artinian-rings/primary-decomposition/colon-by-an-element.md)
- [Prime ideal of a commutative ring](../../prime-ideals-and-radicals/prime-ideal.md)

## Proof depends on

- [The two radical shapes and their product containments](radical-and-prime-products.md)
- [The chain of prime colons when the radical is prime](colons-over-one-prime.md)
- [The chain of prime colons when there are two minimal primes](colons-over-two-primes.md)
- [A two-sided ideal is contained in each of its colons](../../colon-ideals-and-ideal-quotients/two-sided-ideal-lower-bound.md)

## Expansion

Separate the directed union step from the prime test. The nonempty chain gives a directed family of ideals. Identify the union with its supremum using `Submodule.mem_iSup_of_directed`, then test properness and the product condition in individual members.

## Sources

- A. Badawi, [*On 2-absorbing ideals of commutative rings*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/CB302F38931ECC0F26C66D0103965B90/S0004972700039344a.pdf/on-2-absorbing-ideals-of-commutative-rings.pdf), *Bulletin of the Australian Mathematical Society* **75** (2007), 417–429, §2, Theorems 2.4–2.6, pp. 419–421, and the prime in Corollary 2.7, p. 421.
- Mathlib, [`Submodule.mem_iSup_of_directed`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Span/Defs.lean#L357-L360), for membership in the supremum of a nonempty directed family, not for primality.
