# Bose–Einstein integral with an exponential weight

Let $a>0$ and $q\ge 0$ be real. Write $\Gamma$ for Euler's gamma function, $\zeta(s)$ for
the Riemann zeta function and $\zeta(s,b)$ for the Hurwitz zeta function, here given by
$\sum_{n=0}^\infty(n+b)^{-s}$ for real $s>1$ and $b>0$. The integral is finite and

$$
\int_0^\infty \frac{y^a e^{-qy}}{e^y-1}\,dy
=\Gamma(1+a)\,\zeta(1+a,1+q).
$$

At $q=0$ this is the Bose–Einstein integral

$$
\int_0^\infty \frac{y^a}{e^y-1}\,dy=\Gamma(1+a)\,\zeta(1+a).
$$

## Depends on

- [Real powers](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md): the integrands are nonnegative on $(0,\infty)$.

## Proof depends on

- [Real geometric series](../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): for $y>0$ the ratio is $e^{-y}$, giving $(e^y-1)^{-1}=\sum_{m=1}^\infty e^{-my}$.
- [Integration of a nonnegative series](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md): the terms $y^a e^{-(m+q)y}$ are measurable and nonnegative.
- [Euler's gamma integral](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-moments/lintegral-rpow-mul-exp-neg-mul-ioi.md): at shape $1+a$ and rate $m+q$ the term has integral $\Gamma(1+a)/(m+q)^{1+a}$.
- [Convergence of the shifted $p$-series](../../../Analysis/sequences-and-series/convergence/shifted-p-series.md): the shift is $1+q$ and the exponent $1+a$ exceeds one.
- [Dirichlet series of the Riemann zeta function](zeta-dirichlet-series.md): at $q=0$ the sum over $m\ge 1$ uses the real argument $1+a$.

## Sources

- T. M. Apostol, *Zeta and Related Functions*, NIST Digital Library of Mathematical Functions, version 1.2.9 (2026-12-15), [25.11.1](https://dlmf.nist.gov/25.11#E1), [25.11.2](https://dlmf.nist.gov/25.11#E2) and [25.11.25](https://dlmf.nist.gov/25.11#E25) with $s=1+a$, second argument $1+q$ and $1-e^{-y}=e^{-y}(e^y-1)$; [25.5.1](https://dlmf.nist.gov/25.5#E1) for the unweighted integral.
- J. J. Welch, A. Eyre-Walker and D. Waxman, [*Divergence and Polymorphism Under the Nearly Neutral Theory of Molecular Evolution*](https://www.dwaxman.com/Papers/NN.pdf#page=3), Journal of Molecular Evolution 67 (2008), p. 420, (16)–(18), for the geometric expansion and integration term by term with positive $q$.
