# Divisibility is reflected by equal positive exponents in an integrally closed domain

Let $R$ be an integrally closed integral domain, meaning it contains every element of its fraction field integral over $R$. For $a,b\in R$ and a positive integer $n$,

$$a^n\mid b^n\quad\Longleftrightarrow\quad a\mid b.$$

Both divisibilities are taken in $R$: the right-hand condition means $b=ac$ for some $c\in R$. The same exponent is used on both sides of the divisibility on the left; $a$ and $b$ may be zero.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, §(10.21), p. 63, and Definition (10.30), p. 64, for monic equations and integral closedness in the fraction field. These passages do not state the divisibility equivalence; that is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsIntegrallyClosed.pow_dvd_pow_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IntegrallyClosed.lean#L323 "IsIntegrallyClosed.pow_dvd_pow_iff").
