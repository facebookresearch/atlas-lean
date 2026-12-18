# A scalar clears an element exactly when its denominator divides the scalar

Let $R$ be a commutative ring with identity in which every ideal is principal, and let $S$ be a commutative $R$-algebra with structure map $\iota:R\to S$. For $x\in S$ write $d_R(x)$ for the chosen generator of its ideal of clearing scalars. For every $r\in R$,

$$d_R(x)\mid r\quad\Longleftrightarrow\quad \iota(r)x\text{ is integral over }R.$$

Divisibility is in $R$, whereas the product on the right is in $S$. There is no nonzero hypothesis on $r$ or algebraicity hypothesis on $x$.

## Sources

- Deepesh Singhal and Yuxin Lin, [*Primes in denominators of algebraic numbers*](https://arxiv.org/pdf/2211.13822v2), arXiv:2211.13822v2 (15 December 2022), §1, p. 4, contraction identity preceding Theorem 1.12, for integer scalars and an algebraic number. The pinned equivalence also applies over principal ideal rings with zero divisors.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.denominator_dvd_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/Denominator.lean#L56 "Algebra.denominator_dvd_iff").
