# Changing one coefficient by the root modulus

Let $n\ge 2$ and $k\ge 1$ be integers, let $\mu_n$ be $n$ times the product of its distinct prime divisors, and take $f\in 1+x\mathbb Z[[x]]$. For $F\in 1+x\mathbb Z[[x]]$, write $P_n(F)$ for the existence of $g\in 1+x\mathbb Z[[x]]$ with $g^n=F$ under ordinary series multiplication.

The ATLAS account of the root test attributes the following invariance to Heninger, Rains and Sloane (not read; unverified):

$$
P_n(f)\quad\Longleftrightarrow\quad P_n(f+\mu_n x^k).
$$

## Depends on

- [The modulus for integral power-series roots](root-modulus.md)
- [Formal power series](../../README.md), over the integers.

## Proof depends on

- [Units of the power series ring](../../units-order-and-completion/unit-criterion.md), for series with constant coefficient one.
- [Multiplicativity of formal binomial powers](../../binomial-series-subst-mul.md), over $\mathbb Q$ with exponent $1/n$.
- [Integral coefficients of the scaled binomial series](scaled-binomial-coefficients.md)
- [The coefficient of a multivariate formal substitution](../../lagrange-inversion-theorem/coefficientwise-substitution-of-power-series/coefficient-formula.md), in one variable.

## Sources

- ATLAS, [Detecting an integral power-series root by coefficient reduction, invariance under a coefficient change](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/RingTheory/formal-power-series/power-series-quotients-and-subrings/integral-roots-of-unit-power-series/coefficient-reduction.md#L20-L22), citing the proof of Theorem 1, §2, p. 3 of v4 (not read; unverified).
- Mathlib, [binomial series for sums of exponents and natural exponents](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Binomial.lean#L55-L75).
