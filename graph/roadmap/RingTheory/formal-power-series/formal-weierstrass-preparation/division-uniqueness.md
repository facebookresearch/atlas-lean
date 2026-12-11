# Uniqueness of formal division over a separated local ring

Let $(A,\mathfrak m)$ be a commutative local ring with identity such that
$\bigcap_{j\ge 0}\mathfrak m^j=0$. Take $f,g\in A[[X]]$ with $g$ nonzero after
coefficientwise reduction modulo $\mathfrak m$. Let $d$ be the first index where the
reduced coefficient of $g$ is nonzero. Suppose $q_1,q_2\in A[[X]]$ and
$r_1,r_2\in A[X]$ satisfy

$$ f=gq_1+r_1=gq_2+r_2,\qquad \deg r_1<d,\quad \deg r_2<d. $$

Then $q_1=q_2$ and $r_1=r_2$. The zero polynomial has degree $-\infty$; the result
also covers $d=0$. Only separation, not completeness, is assumed.

## Sources

- Marcel Mohyla, [*The Iwasawa Algebra*](https://math.uni.lu/~wiese/teaching/Iwasawa-files/IwasawaAlgebra.pdf), seminar notes of May 14, 2008, Theorem 4.2, p. 1, and its uniqueness argument on p. 2, for complete $p$-adic integer coefficients; it does not assert uniqueness for every separated local ring.
- Pinned formal statement: [PowerSeries.IsWeierstrassDivision.elim](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L576 "PowerSeries.IsWeierstrassDivision.elim").
