# Detecting an integral power-series root by coefficient reduction

Let $n\ge 2$ be an integer and let $f\in 1+x\mathbb Z[[x]]$. Put

$$
\mu_n=n\prod_{p\mid n} p,
$$

where the product runs over the distinct prime divisors of $n$. Write $A=\mathbb Z/\mu_n\mathbb Z$ and let $\bar f\in A[[x]]$ be the series obtained by reducing each coefficient of $f$ modulo $\mu_n$.

There is a series $g\in 1+x\mathbb Z[[x]]$ with $g^n=f$ if and only if there is a series $h\in 1+xA[[x]]$ with $h^n=\bar f$. The powers are taken by ordinary multiplication of formal series. On the right, the equality is in every degree, not just up to some power of $x$.

## Depends on

- [Formal power series](../../README.md), over the integers and over the residue class ring $A$.
- [Congruences and modular arithmetic](../../../../NumberTheory/congruences/congruences-modular-arithmetic/README.md), for integer coefficients modulo $\mu_n$. The coefficient ring map induces the series reduction.

## Proof depends on

- [Multiplicativity of formal binomial powers](../../binomial-series-subst-mul.md) over $\mathbb Q$, with exponent $1/n$. In the proof of Theorem 1 (v4, p. 3), changing the coefficient of $x^k$ by $\mu_n$ for $k\ge 1$ gives a binomial expansion with coefficients $\mu_n^r\binom{1/n}{r}$. A series with constant term one is a unit over $\mathbb Z$, so the inverse powers of the original series have integer coefficients.
- [Legendre's formula with integer summands](../../../../NumberTheory/distribution-of-primes/prime-gaps-short-intervals/breusch-s-theorem-on-primes-between-x-and-9x-8/part-07/legendre-sum9.md), for the valuation of $r!$ at primes dividing $n$. For a prime $p$ not dividing $n$, $1/n$ is a $p$-adic integer and so is its binomial coefficient of order $r$. These are the two integrality checks in Heninger–Rains–Sloane, §2, proof of Theorem 1, p. 3 of v4.
- Heninger–Rains–Sloane, same proof: integrality of the normalized root is unchanged by these coefficient perturbations. For a fixed output degree only input coefficients up to that degree enter the binomial expansion. A root over $A$ can be lifted coefficient by coefficient to an integer series of constant term one; its $n$th power and $f$ have the same reduction.

## Expansion

Formalize the coefficientwise reduction and the two directions of the power test in Theorem 1, using the valuation argument for the reverse implication.

## Sources

- Nadia Heninger, E. M. Rains and N. J. A. Sloane, [*On the integrality of nth roots of generating functions*](https://doi.org/10.1016/j.jcta.2006.03.018), *Journal of Combinatorial Theory, Series A* **113** (2006), no. 8, 1732–1745. Locators refer to [arXiv:math/0509316v4](https://arxiv.org/pdf/math/0509316v4): §1, p. 2, defines the constant-term-one series and their $n$th powers; §2, p. 3, defines $\mu_n$ and gives Theorem 1 and its proof.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for [coefficientwise maps of power series](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L477), the [constant-coefficient unit criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Inverse.lean#L91) and the [binomial ring of $p$-adic integers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/MahlerBasis.lean#L74).
