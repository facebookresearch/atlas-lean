# Shifting a Laurent series into an ordinary power series

Let $f=\sum_{i\in\mathbb Z}a_iX^i$ have coefficients in a unital semiring $R$, whose multiplication need not commute. For $f\ne 0$, let $m$ be its least index with nonzero coefficient; for $f=0$ put $m=0$. Form the ordinary power series $g$ whose coefficient in degree $j\ge 0$ is $a_{m+j}$. In $R((X))$ one has

$$
X^m g=f,
$$

where $X^m$ denotes the Laurent monomial with coefficient $1$ in degree $m$. The assertion does not require the coefficient $a_m$ to be invertible.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (16 June 2008), §16.8.2, proof of Theorem 16.29, p. 448, for a nonzero series with invertible initial coefficient over a commutative ring; the pinned factorization does not require that coefficient condition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [LaurentSeries.single_order_mul_powerSeriesPart](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LaurentSeries.lean#L256 "LaurentSeries.single_order_mul_powerSeriesPart").
