# Integral coefficients of the scaled binomial series

Let $n\ge 2$ and $r\ge 0$ be integers. Put $\mu_n=n\prod_{p\mid n}p$, with one factor for each distinct prime divisor. For $a\in\mathbb Q$, write $\binom{a}{r}=\frac{1}{r!}\prod_{j=0}^{r-1}(a-j)$, with empty product $1$.

The ATLAS account of the root test attributes the following integrality claim to Heninger, Rains and Sloane (not read; unverified):

$$
\mu_n^r\binom{1/n}{r}\in\mathbb Z.
$$

## Depends on

- [The modulus for integral power-series roots](root-modulus.md)
- [The recursive factorial function](../../../../Combinatorics/elementary-enumeration/factorials-and-factorial-powers/the-recursive-factorial-function.md)

## Proof depends on

- [Legendre's formula with integer summands](../../../../NumberTheory/distribution-of-primes/prime-gaps-short-intervals/breusch-s-theorem-on-primes-between-x-and-9x-8/part-07/legendre-sum9.md), for the valuation of $r!$ at primes dividing $n$.
- [The binomial ring of $p$-adic integers](p-adic-binomial-ring.md), for the binomial coefficient of order $r$ at $1/n\in\mathbb Z_p$ when $p\nmid n$.

## Sources

- ATLAS, [Detecting an integral power-series root by coefficient reduction, the two integrality checks](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/RingTheory/formal-power-series/power-series-quotients-and-subrings/integral-roots-of-unit-power-series/coefficient-reduction.md#L20-L21), citing the proof of Theorem 1, §2, p. 3 of v4 (not read; unverified).
- Mathlib, [falling factorials and binomial coefficients in a binomial ring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Binomial.lean#L383-L402) and [the upper bound on the valuation of a factorial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/PadicVal/Basic.lean#L716-L719).
