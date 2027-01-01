# The Euler product for power-free values of squarefree polynomials

Let $f\in\mathbb Z[T]$ be squarefree over $\mathbb Q$, of degree $d\ge 9$, and set
$k=d-2$. For $q\ge 1$ let $r_f(q)$ count the classes $a\in\mathbb Z/q\mathbb Z$
with $f(a)=0$ in that ring. Assume that for each prime $p$ there is an integer $m$,
possibly depending on $p$, with $p^k\nmid f(m)$. Equivalently, $r_f(p^k)<p^k$
for every prime $p$.

The Euler product

$$
C_{f,k}=\prod_{p\text{ prime}}\left(1-\frac{r_f(p^k)}{p^k}\right)
$$

converges absolutely and is strictly positive. The partial products are indexed by
finite sets of primes ordered by inclusion, with empty product one.

## Depends on

- [Polynomials in one variable](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Squarefree elements](../../../../../Algebra/divisibility-and-gcd/squarefree-elements/statement.md)
- [Prime number](../../../../primes-primality/prime-number.md)
- [Convergence of finite partial products](../../../../../Topology/infinite-sums/infinite-products-along-a-summation-filter/convergence-of-finite-partial-products.md)

## Proof depends on

- [The degree bound for roots over a domain](../../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)
- [One-step Hensel root count](../../../../p-adic-numbers/roots-of-p-adic-polynomials/card-hensel-lift-digits.md)
- [Reciprocal real powers on the natural numbers](../../../../../Analysis/sequences-and-series/convergence/convergence-tests/the-threshold-for-convergence-of-a-p-series/reciprocal-real-powers-on-the-natural-numbers.md)
- [Logarithms of summable perturbations of one](summable-logarithms.md)
- [Exponentiating a sum of real logarithms](product-from-real-logarithms.md)

## Expansion

Separate the bound $r_f(p^k)\le d$ away from primes dividing the discriminant
from the summability of the root fractions. Positivity requires the local condition
also at the exceptional primes.

## Sources

- K. Lapkova and S. Y. Xiao, [*Density of power-free values of polynomials*](https://arxiv.org/pdf/1801.04481), Mathematika, arXiv:1801.04481 (2018), §1, Theorem 1.1 and the two displays and paragraph following it, p. 2, with one variable. For the root bound see §2.1, proof of Lemma 2.2, p. 5, just before (2.7).
