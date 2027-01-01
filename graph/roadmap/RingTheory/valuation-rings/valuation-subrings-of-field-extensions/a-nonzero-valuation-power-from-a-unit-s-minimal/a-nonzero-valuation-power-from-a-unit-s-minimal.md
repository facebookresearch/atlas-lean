# A nonzero valuation power from a unit's minimal polynomial in a finite field extension

Let $L$ be a finite extension of a field $K$ of degree $d$. Let $v$ be a multiplicative valuation on $K$ with values in a linearly ordered commutative group with zero. For a unit $x\in L$, let $m$ be its monic minimal polynomial over $K$ and $e$ its natural-number degree. Then $v(m(0))^{\lfloor d/e\rfloor}$ is nonzero; $m(0)$ denotes the constant coefficient and the exponent uses natural-number quotient. Since $1\le e\le d$, the quotient is a positive natural number: neither a zero denominator nor a zero exponent occurs. When $d=1$, also $e=1$ and the exponent is one.

## Sources

- Mathlib, [`Valuation.pow_coeff_zero_ne_zero_of_unit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Minpoly.lean#L49 "Valuation.pow_coeff_zero_ne_zero_of_unit").
