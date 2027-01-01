# Coefficients under a change of semiring for formal power series

Let $R$ and $S$ be semirings with identity, not necessarily commutative, and let $\varphi:R\to S$ be a unital semiring homomorphism. Write $\varphi_*:R[[X]]\to S[[X]]$ for the induced homomorphism of formal power series semirings in one variable $X$ commuting with the coefficients. For every series $F=\sum_{i\ge 0}a_i X^i\in R[[X]]$ and every integer $n\ge 0$, the coefficient of $X^n$ in $\varphi_*(F)$ is $\varphi(a_n)$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.coeff_map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L477-L478 "PowerSeries.coeff_map").
