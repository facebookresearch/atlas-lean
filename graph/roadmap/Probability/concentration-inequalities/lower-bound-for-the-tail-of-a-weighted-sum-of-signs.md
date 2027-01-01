# A sharp lower bound for the tail of a weighted sum of signs

Let $a_1,\dots,a_N$ be real numbers, not all $0$, and put $s=(\sum_\nu a_\nu^2)^{1/2}$. Let $\varepsilon_1,\dots,\varepsilon_N$ be independent random variables, each equal to $1$ or $-1$ with probability $1/2$. Let $0<\gamma\le1$, and let $X$ be a real number with

$$
X\ge\frac{16}{\gamma}\qquad\text{and}\qquad X\max_\nu|a_\nu|\le\frac{\sqrt\gamma}{3}\,s .
$$

Then

$$
P\Bigl(\sum_{\nu=1}^N a_\nu\varepsilon_\nu\ge Xs\Bigr)\ge\exp\Bigl(-(1+\gamma)\frac{X^2}{2}\Bigr).
$$

The upper bound $\exp(-X^2/2)$ holds for every $X\ge0$. So the exponent is right up to the factor $1+\gamma$ as long as no single weight is too large.

## Depends on

None.

## Proof depends on

- [Cubic lower bound for the hyperbolic tangent](../../Analysis/special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/sub-pow-three-div-three-le-tanh.md) and [its Lipschitz bound at the origin](../../Analysis/special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/abs-tanh-le-abs.md), for the mean under the tilted law
- [Derivative of the hyperbolic tangent](../../Analysis/special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/has-deriv-at-tanh.md), for the second derivative of $\ln\cosh$
- [Chebyshev's inequality](../moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Exponential moment of a Rademacher sum](../../ComputerScience/machine-learning/generalization-bounds-and-concentration/rademacher-complexity/average-exp-sign-corr-le.md), and [Markov's inequality](../stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md), for the remark on the upper bound

## Expansion

- Source check: compare with Kolmogorov's exponential bounds for sums of bounded independent variables in a textbook on limit theorems, and cite an exact locator.

## Sources

- The statement in this form and its proof are derived here.
