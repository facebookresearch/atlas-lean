# An ideal maximal outside an Oka family is prime

Let $\mathcal F$ be an Oka family of ideals of a commutative semiring $R$ with identity. If an ideal $I$ does not belong to $\mathcal F$ but every ideal strictly containing $I$ does, then $I$ is prime: $I\ne R$, and $ab\in I$ forces $a\in I$ or $b\in I$. Maximality is among the ideals outside $\mathcal F$, not among all proper ideals.

## Sources

- T. Y. Lam and M. L. Reyes, [*A Prime Ideal Principle in Commutative Algebra*](https://www.math.uci.edu/~mreyes/oka1.pdf), *Journal of Algebra* 319 (2008), 3006–3027, §2, Prime Ideal Principle 2.4, author PDF p. 4, for the Oka alternative over commutative rings with identity. The theorem there also treats another class of families; the pinned result concerns Oka families over commutative semirings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.IsOka.isPrime_of_maximal_not](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Oka.lean#L49 "Ideal.IsOka.isPrime_of_maximal_not").
