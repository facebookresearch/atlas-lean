# A coefficient of a binomial power at a multiple of a positive exponent

Let $R$ be a commutative binomial ring with identity and $G$ a linearly ordered additive commutative monoid in which translation preserves and reflects order. Choose $g\in G$ with $g>0$ and $a,s\in R$. Write $aT^g$ for the Hahn series concentrated at exponent $g$ with coefficient $a$. Then $1+aT^g$ is a principal unit, and for every natural number $k$ its binomial power satisfies

$$[T^{kg}]\,(1+aT^g)^s=\binom{s}{k}\,a^k.$$

Here $kg$ is the sum of $k$ copies of $g$, not a product in $G$; the coefficient formula includes $k=0$ and $a=0$. It identifies the coefficient at the specified multiple, without requiring an order or a field structure on $R$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.coeff_toOrderTopSubOnePos_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Binomial.lean#L111 "HahnSeries.coeff_toOrderTopSubOnePos_pow").
