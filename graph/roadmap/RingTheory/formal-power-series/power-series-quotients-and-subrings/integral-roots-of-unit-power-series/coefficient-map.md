# Changing the coefficients of a formal power series

Let $R$ and $S$ be semirings with identity, not necessarily commutative, and let $\varphi:R\to S$ be a unital semiring homomorphism. The induced unital semiring homomorphism $\varphi_*:R[[x]]\to S[[x]]$ acts by

$$
\varphi_*\left(\sum_{i\ge 0}a_i x^i\right)=\sum_{i\ge 0}\varphi(a_i)x^i.
$$

Here $x$ commutes with all coefficients in both series rings.

## Sources

- Mathlib, [the induced homomorphism and its coefficient formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L460-L478).
