# Computing a valuation that makes the variable large

Let $k$ be a field and $v$ a multiplicative valuation on $k(X)$ with values in a linearly ordered commutative group with zero. Assume $v(c)=1$ for each nonzero constant $c\in k$ and $v(X)>1$. For every nonzero $f=P/Q$ with $P,Q\in k[X]$ nonzero,

$$v(f)=v(X)^{\deg P-\deg Q},$$

where the exponent is an integer.

Source: Mathlib, [Ostrowski, line 38](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/RatFunc/Ostrowski.lean#L38 "RatFunc.valuation_eq_valuation_X_zpow_intDegree_of_one_lt_valuation_X").
