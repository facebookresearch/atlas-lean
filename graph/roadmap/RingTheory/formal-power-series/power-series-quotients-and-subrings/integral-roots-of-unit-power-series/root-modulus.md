# The modulus for integral power-series roots

For an integer $n\ge 2$, the modulus $\mu_n$ in the power-series root test is

$$
\mu_n=n\prod_{\substack{p\text{ prime}\\p\mid n}}p.
$$

Each prime divisor occurs just once in the product, regardless of its multiplicity in $n$.

## Depends on

- [Prime numbers](../../../../NumberTheory/primes-primality/prime-number.md)

## Sources

- Nadia Heninger, E. M. Rains and N. J. A. Sloane, *On the integrality of nth roots of generating functions*, *Journal of Combinatorial Theory, Series A* **113** (2006), 1732–1745, arXiv:math/0509316v4, §2, p. 3 (not read; unverified).
- ATLAS, [Detecting an integral power-series root by coefficient reduction, definition of the modulus](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/RingTheory/formal-power-series/power-series-quotients-and-subrings/integral-roots-of-unit-power-series/coefficient-reduction.md#L3-L9).
- Mathlib, [the set of prime divisors of a nonzero natural number](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/PrimeFin.lean#L45).
