# An explicit bound for partial sums of a multiplicative function

Let $x \ge e^{100}$ and $y \ge e^{10}$ be real numbers, and let $f$ be a multiplicative function such
that $0 \le f(p^\alpha) \le \exp(2\alpha/3)$ for all primes $p$ and integers $\alpha \ge 1$, and
$f(p^\alpha) = p^{2\alpha/(3 \log y)}$ for all primes $p \le y$. Then

$$
\sum_{n \le x} f(n) \le 9.68765388\, x \prod_{p \le x} \Bigl( \Bigl(1 - \frac{1}{p}\Bigr) \sum_{\alpha \ge 0} \frac{f(p^\alpha)}{p^\alpha} \Bigr),
$$

where $p$ runs over the primes $p \le x$ and $\log$ is the natural logarithm.

## Depends on

All terminology is defined in the statement.

## Proof depends on

- [Partial sums of a multiplicative function from its prime values](multiplicative-sum-from-prime-values.md)
- [Dusart's lower bound for the Mertens product](mertens-product-lower-bound.md)
- [Dusart's second-order upper bound for $\pi(x)$](../../../../distribution-of-primes/prime-number-theorem/explicit-bounds-for-the-prime-counting-function/dusart-pi-upper-second-order.md)

The Chebyshev-function bound and the numerical constants are specified under Expansion.

## Expansion

This node is still to be broken down. Bayless and Kinlaw apply the linked lemma with
$A = 1.94773551$, from $\theta(x) < 1.00000075x$ for all $x > 0$ (Platt and Trudgian, their
reference [17], Corollary 2), and $B = 2.49148854$, from three numerical estimates: the prime $2$
(less than $1.23661725$), the primes $3 \le p < e^{10}$ (less than $1.25448156$), and the primes
$p > e^{10}$ by partial summation with the linked bound for $\pi$ (less than $0.00038973$). They then
use $1.781072775 \prod_{p \le x}(1 - 1/p) \ge 1/\log x$ for $x \ge e^{100}$ from the linked Mertens
product bound, and $5.43922405 \cdot 1.781072775 < 9.68765388$. A good expansion states the cited
Chebyshev bound as an input and the numerical estimates as checked computations.

## Sources

- Jonathan Bayless and Paul Kinlaw, *Explicit Bounds for the Sum of Reciprocals of Pseudoprimes and
  Carmichael Numbers*, Journal of Integer Sequences 20 (2017), Article 17.6.4, §2, Lemma 9 and its proof,
  pp. 4–5: <https://cs.uwaterloo.ca/journals/JIS/VOL20/Bayless/bayless3.html>.
