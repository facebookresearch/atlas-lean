# Bounds for Page's entropy formula

For integers $1 \le m \le n$ let

$$
P(m, n) = \sum_{k = n+1}^{mn} \frac1k - \frac{m - 1}{2n} ,
$$

the value of the [average entanglement entropy](page-average-entanglement-entropy.md) in nats. Then

$$
\frac1{2mn} \le P(m, n) - \Bigl(\ln m - \frac m{2n}\Bigr) \le \frac1{2n} ,
$$

with equality on the right exactly for $m = 1$. Moreover $P(m, n) \le \ln m - \frac{m-1}{2n} \le \ln m$, with equality in $P(m,n) \le \ln m$ only for $m = 1$. For example $P(1, n) = 0$ and $P(2, 2) = \frac13$.

## Depends on

None.

## Proof depends on

- [Hermite–Hadamard inequality](../../Analysis/inequalities/hermite-hadamard.md), for $f(x)=1/x$, convex on $(0,\infty)$: the midpoint bound $1/k\le\int_{k-1/2}^{k+1/2}dx/x$ and the trapezoid bound $\int_k^{k+1}dx/x\le\frac12\bigl(\frac1k+\frac1{k+1}\bigr)$.
- [Derivative of the logarithm of absolute value on each half-line](../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/planar-first-integrals-by-integrating-factors/derivative-of-log-abs-on-half-lines.md) and [Integral of a derivative on an ordered interval](../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for $\int_a^bdx/x=\ln b-\ln a$ when $0<a\le b$.
- [Real logarithm of a quotient](../../Physics/quantities-and-measurement/quantity-calculus-and-dimensionless-groups/log-ratio-eq-log-sub-log.md), for $\ln(mn)-\ln n=\ln m$ and $\ln\frac{mn+1/2}{n+1/2}$.
- The function $x\mapsto x^{-1}$ is convex on $(0,\infty)$, as the integer power $x^{-1}$ (plain text; Mathlib, `convexOn_zpow` at exponent $-1$ with `zpow_neg_one`); it is continuous, hence interval integrable, on each positive interval (plain text; Mathlib, `ContinuousOn.intervalIntegrable`); integrals over adjacent intervals add (plain text; Mathlib, `intervalIntegral.sum_integral_adjacent_intervals`); and the logarithm is strictly increasing on $(0,\infty)$ (plain text; Mathlib, `Real.log_le_log_iff`, `Real.log_lt_log`).
- Termwise comparison of finite sums, the shift $k\mapsto k+1$ of a summation index, and splitting a finite sum at one term (plain text; Mathlib, `Finset.sum_le_sum`, `Finset.sum_Ico_add`, `Finset.sum_Ioc_consecutive`). A sum of sums splits into two sums (Mathlib, `Finset.sum_add_distrib`), and a constant factor $1/2$ comes out of a finite sum ([Multiplying a finite sum by a constant](../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md)).

## Expansion

- Formalize the statement.

## Related topics

- [Page's average entanglement entropy](page-average-entanglement-entropy.md)

## Sources

- The statement is derived here.
