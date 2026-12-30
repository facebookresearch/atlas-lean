# Reducing a power witness to exponent one outside a prime

Let $R$ be a commutative ring with identity $1\ne 0$, let $I$ be a nonzero proper two-absorbing ideal of $R$, and let $Q$ be a prime ideal of $R$ containing $I$. For every $x\in R\setminus Q$, every $c\in R$, and every positive integer $n$, if $cx^n\in I$, then $cx\in I$.

## Depends on

- [The two-absorbing condition on an ideal](element-test.md)
- [Prime ideal of a commutative ring](../../prime-ideals-and-radicals/prime-ideal.md)

## Proof depends on

- [The two-absorbing condition on an ideal](element-test.md)
- [Prime ideal of a commutative ring](../../prime-ideals-and-radicals/prime-ideal.md)

## Remarks

Let $k$ be the least positive integer for which $cx^k\in I$. If $k>1$, apply two absorption to $c$, $x$, and $x^{k-1}$. The pairwise product $x^k$ is outside $Q$ by primality, so it is outside $I$. Thus $cx\in I$ or $cx^{k-1}\in I$, and either conclusion contradicts the minimality of $k$. Hence $k=1$.

## Sources

- A. Badawi, [*On 2-absorbing ideals of commutative rings*](https://doi.org/10.1017/S0004972700039344), *Bulletin of the Australian Mathematical Society* 75 (2007), 417–429, §2, proof of Theorem 2.3, p. 419, the step reducing the two power witnesses from Lemma 2.2 to first powers.
