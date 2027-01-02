# Euler product of an absolutely convergent Dirichlet series with multiplicative coefficients

Let $b$ be a complex-valued arithmetic function on the positive integers with $b(1)=1$ and
$b(mn)=b(m)b(n)$ whenever $m$ and $n$ are coprime. Fix $s\in\mathbb C$ such that
$\sum_{n\ge 1}|b(n)n^{-s}|<\infty$. For each prime $p$ the series

$$F_p(s)=\sum_{r\ge 0} b(p^r)p^{-rs}$$

converges absolutely. The Euler product satisfies

$$\sum_p |F_p(s)-1|<\infty,\qquad \prod_p F_p(s)=\sum_{n\ge 1} b(n)n^{-s}.$$

Here the partial products run over primes $p\le x$ as the integer $x$ tends to infinity. A zero factor is allowed.
For $b(n)=1$ for all $n\ge 1$ and $\operatorname{Re}(s)>1$, the absolutely convergent series and product are

$$\zeta(s)=\sum_{n\ge 1} n^{-s}=\prod_p (1-p^{-s})^{-1}.$$

## Depends on

- [Arithmetic function on the positive integers](../../../../../arithmetic-functions/multiplicative-functions/arithmetic-function.md)
- [Prime number](../../../../../primes-primality/prime-number.md)
- [A single-valued power for complex arguments](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/complex-powers-on-the-principal-branch/a-single-valued-power-for-complex-arguments.md), with positive real bases
- [Convergence and absolute convergence of a complex product](../../../../../../Analysis/complex-analysis/infinite-products-of-complex-numbers/convergence-of-complex-partial-products.md), with the primes in increasing order

## Proof depends on

- [A positive natural number is the product of its recorded prime powers](../../../../../primes-primality/divisibility-factorization/reconstruction-from-prime-power-factors/a-positive-natural-number-is-the-product-of-its.md), for the integers in a finite product of local series
- [Absolute summability in a complete seminormed group](../../../../../../Analysis/sequences-and-series/convergence/convergence-tests/summable-norms-imply-summability/absolute-summability-in-a-complete-seminormed-gr.md), for the sums over prime powers
- [Modulus of a complex power of a positive real](../../../../../zeta-l-functions/dirichlet-l-functions/perron-s-formula/norm-cpow-of-real.md), for $|n^{-s}|=n^{-\operatorname{Re}(s)}$
- [Reciprocal real powers on the natural numbers](../../../../../../Analysis/sequences-and-series/convergence/convergence-tests/the-threshold-for-convergence-of-a-p-series/reciprocal-real-powers-on-the-natural-numbers.md), for absolute convergence of the zeta series
- [Tail of a geometric series](../../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md), starting at zero for the local factors of $\zeta$

## Expansion

Link the two estimates in the proof of Theorem 2.3.2: the bound for $\sum_p |F_p(s)-1|$ by the absolute sum over
prime powers $p^r$ with $r\ge 1$, and the bound for the error of the product over $p\le x$ by the absolute tail
of the Dirichlet series over $n>x$.

## Sources

- Jan-Hendrik Evertse, *Analytic Number Theory (Mastermath), Part I: Prime Number Theory*, Leiden University lecture notes,
  [chapter 2, Dirichlet series and arithmetic functions](https://pub.math.leidenuniv.nl/~evertsejh/ant20-2.pdf)
  (PDF generated October 7, 2026): pp. 75, 79 and §2.2, pp. 80–81, including Lemma 2.2.1(i), for the conventions;
  §2.3, Theorem 2.3.2, (2.3.1) and its proof, p. 85, for the product and convergence estimates;
  Corollary 2.3.3 and Example 1 following it, p. 86, for the zeta function.
