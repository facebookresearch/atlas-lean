# Multiplier transfer outside a prime radical

**Lemma (Badawi, §2, proof of Theorem 2.5, p. 420).** Let $R$ be a commutative ring with $1\ne 0$, and let $I$ be a nonzero proper two-absorbing ideal whose radical $P=\sqrt I$ is prime. Take $x,y\in P\setminus I$ and $z,w\in R\setminus P$. If $zx\in I$, $zy\notin I$, and $wy\in I$, then $wx\in I$.

## Proof

The product $z(x+y)w$ lies in $I$ because it is the sum of $w(zx)$ and $z(wy)$. But $zw\notin I$, since $P$ is prime and neither factor lies in $P$. Also $z(x+y)\notin I$: otherwise subtracting $zx$ would put $zy$ in $I$. Two absorption applied to $z$, $x+y$, and $w$ therefore gives $(x+y)w\in I$. Subtracting $wy$ gives $wx\in I$.

## Depends on

- [The two-absorbing condition on an ideal](element-test.md)
- [Radical of an ideal](../radical-of-ideal.md)
- [Prime ideal of a commutative ring](../../prime-ideals-and-radicals/prime-ideal.md)

## Sources

- A. Badawi, [*On 2-absorbing ideals of commutative rings*](https://doi.org/10.1017/S0004972700039344), *Bulletin of the Australian Mathematical Society* 75 (2007), 417–429, §2, proof of Theorem 2.5, second paragraph, p. 420.
