# Weighted Riemann sums for the laws of a Lévy process

Let $X=(X_t)_{t\ge 0}$ be a real Lévy process starting at zero and let $q>0$.
Suppose $f:\mathbb R\to\mathbb C$ is continuous and $|f(x)|\le C\min(1,|x|)$ for
all $x\in\mathbb R$ and some finite $C\ge 0$. Then

$$
\lim_{h\downarrow 0}\sum_{k=1}^\infty \frac{e^{-qkh}}{k}\,\mathbb E f(X_{kh})
=\int_0^\infty \frac{e^{-qt}}{t}\,\mathbb E f(X_t)\,dt.
$$

The integral and each series for $h>0$ converge absolutely, even with $f$ replaced by $|f|$.
More precisely, there is a finite $K\ge 0$ independent of $h$ such that, for all $h,t>0$,
with $u=h\lceil t/h\rceil$,

$$
\frac{e^{-qu}}{u}\,\mathbb E |f(X_u)|\le K\frac{e^{-qt}}{\sqrt t}.
$$

## Depends on

- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Lévy–Itô path decomposition](levy-ito-path-decomposition.md)
- [Poisson random measure of jumps of a Lévy process](poisson-random-measure-of-levy-jumps.md)
- [Dominated convergence along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Lévy process and characteristic exponent](levy-process-definition.md): item 5 gives almost sure right continuity for the right-endpoint approximation.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): integrate the simple function supported on the first finitely many cells.
- [Truncated first moment of a Lévy process](truncated-first-moment-of-a-levy-process.md): bound $\mathbb E|f(X_u)|$ for $0<u\le1$.
- [Monotonicity of the integral almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): compare $|f(X_u)|$ with $C\min(1,|X_u|)$.
- [Additivity and positive homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-nonnegative-additive-homogeneous.md): take the constant out of the nonnegative expectation.
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): bound $|\mathbb E f(X_u)|$ by $\mathbb E|f(X_u)|$.
- [Constant functions are integrable on a finite measure space](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md): the bound $C$ is integrable on the probability space, so pathwise right continuity passes to expectations by dominated convergence.
- [Regularity of the real exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/cont-diff-exp.md): the exponential weight is continuous at each positive time.
- [Derivative of the real exponential](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/green-functions-for-dirichlet-problems/real-exponential-derivative.md): the derivative of the real exponential equals the exponential.
- [The real exponential function is strictly positive](../../../Biology/biochemistry/molecular-foundations/two-state-unfolding-model/equilibrium-constant-pos.md): the derivative is positive.
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): compare $e^{-qu}$ with $e^{-qt}$ for $u\ge t$.
- [Euler's gamma integral](../../distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-moments/lintegral-rpow-mul-exp-neg-mul-ioi.md): take $a=1/2$ and $r=q$ for the integrable majorant.
- [Lebesgue measure of a half-open interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md): each cell $((k-1)h,kh]$ has length $h$.
- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md): recover the time integrand as a pointwise limit of measurable step functions.

## Expansion

Formalize the right-endpoint step functions on $(0,\infty)$ and their common
integrable bound. Compare the time weight with the cited formulas in Sato.

## Sources

- The Riemann-sum limit and uniform bound are derived here. For the time weight: [K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), Chapter 9 (Theorem 45.2(ii), p. 334, (45.2)–(45.4))][sato1999levy] (not read; unverified).

[sato1999levy]: https://www.cmat.edu.uy/~mordecki/digital-library/Sato_LevyProcessesInfinitelyDivisibleDistributions_1999.pdf
