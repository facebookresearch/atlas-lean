# The chain of prime colons when the radical is prime

In a commutative ring $R$ with $1\ne0$, let $I$ be a two-absorbing ideal. Assume $I\ne\sqrt I=P$, where $P$ is prime. Write $B_x=(I:x)=\{r\in R:rx\in I\}$. For every $x\in P\setminus I$, the ideal $B_x$ is prime and contains $P$. For any two such elements $x,y$, the ideals $B_x$ and $B_y$ are comparable by inclusion; they need not be declared equal.

## Depends on

- [The colon of an ideal by an element](../../../../noetherian-and-artinian-rings/primary-decomposition/colon-by-an-element.md)
- [The two-absorbing condition on an ideal](element-test.md)
- [Radical of an ideal](../radical-of-ideal.md)
- [Prime ideal of a commutative ring](../../prime-ideals-and-radicals/prime-ideal.md)
- [Ideal of a ring](../../ideal.md)

## Proof depends on

- [The two radical shapes and their product containments](radical-and-prime-products.md)
- [The two-absorbing condition on an ideal](element-test.md)
- [Prime ideal of a commutative ring](../../prime-ideals-and-radicals/prime-ideal.md)
- [Multiplier transfer outside a prime radical](multiplier-transfer-outside-prime-radical.md)

## Expansion

Use $P^2\subseteq I$ to put $P$ inside every $B_x$. For primality, if $ab\in B_x$ and neither factor lies in $P$, then $ab\notin I$, so the three-factor test on $abx$ puts $a$ or $b$ in $B_x$. For comparability, if $z\in B_x\setminus B_y$, then $z\notin P$; apply [Multiplier transfer outside a prime radical](multiplier-transfer-outside-prime-radical.md) to each $w\in B_y\setminus P$ to obtain $w\in B_x$. The elements of $B_y$ in $P$ already lie in $B_x$. Both arguments rely on the square containment in [The two radical shapes and their product containments](radical-and-prime-products.md).

## Sources

- A. Badawi, [*On 2-absorbing ideals of commutative rings*](https://doi.org/10.1017/S0004972700039344), *Bulletin of the Australian Mathematical Society* 75 (2007), 417–429, §2, Theorem 2.5 and proof, p. 420.
