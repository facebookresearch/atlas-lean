# Negative moments of subcritical Gaussian multiplicative chaos

The total mass of mollified subcritical Gaussian multiplicative chaos has finite moments of every negative order.

Let $d$ be a positive integer, let $D \subset \mathbb R^d$ be a bounded domain, and let $h$ be a centered log-correlated Gaussian field on $D$ with covariance kernel

$$
K(x,y)=\log\frac{1}{|x-y|}+g(x,y).
$$

Assume that $g$ is continuous on $\overline D\times\overline D$ and that $\iint_{D\times D}K(x,y)f(x)f(y)\,dx\,dy>0$ for every nonzero smooth real test function $f$ of compact support in $D$.

Extend $h$ by zero outside $D$. Let $\theta$ be a Borel probability measure supported on the closed unit ball whose logarithmic potential $x\mapsto\int \log(1/|x-y|)\,\theta(dy)$ is continuous on the closed ball of radius $5$ centered at $0$. For $\varepsilon>0$, let $h_\varepsilon(x)$ be the field tested against the image of $\theta$ under $y\mapsto x+\varepsilon y$. Let $0\le\gamma<\sqrt{2d}$. Write $M_\gamma$ for the Lebesgue-reference chaos, defined for each Borel $S\subseteq D$ by the limit in probability

$$
M_\gamma(S)=\lim_{\varepsilon\downarrow0}\int_S\exp\left(\gamma h_\varepsilon(x)-\frac{\gamma^2}{2}\mathbb E[h_\varepsilon(x)^2]\right)\,dx.
$$

For a negative real exponent $q$, use $0^q=+\infty$ and take the expectation as the nonnegative extended integral over the underlying probability space.

Then for every $q<0$,

$$
\mathbb E[M_\gamma(D)^q]<\infty.
$$

## Depends on

- [Log-correlated Gaussian field](log-correlated-gaussian-field.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)
- [Nonnegative Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Real logarithm on positive arguments](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Real power of a strictly positive mass](../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Push-forward of a probability measure](../../foundations/probability-measures/probability-measure-map.md)
- [Convergence in probability](../../convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md)
- [Real exponential](../../../Analysis/special-functions/elementary-transcendental-functions/real-exponential-power-series.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Small negative moments of subcritical Gaussian multiplicative chaos](gmc-small-negative-moments.md)
- [Kahane's convexity inequality for Gaussian multiplicative chaos](kahane-convexity-inequality.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)
- [Weighted arithmetic–geometric mean inequality](../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/weighted-am-gm-inequality/weighted-am-gm-inequality.md)
- [Joint law of a finite independent family](../../foundations/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Exponential integral for a normal law](../../linear-models-multivariate/logistic-negative-log-likelihood-convexity-gradi/measurement-error-in-logistic-regression/integral-exp-affine-gaussian-real.md)
- [Convexity of negative powers](../../../MeasureTheory/optimal-transport/displacement-convexity/convex-on-rpow-neg.md)
- [Tonelli's theorem](../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md)
- [Convergence in probability via subsequential almost-sure convergence](../../convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md)
- [Dominated convergence for nonnegative functions](../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Monotone convergence for nonnegative integrals](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Expansion

Link the covariance domination on separated open restrictions by independent Gaussian copies plus a single common Gaussian shift, and the corresponding factorization of their regularized chaos masses. Link the resulting comparison for limiting masses at a negative power, including its bounded convex test version and the passage to the extended negative power. Link the nonnegative product-integral factorization for independent masses and the Gaussian shift.

## Remarks

The source's claims beyond the statement above. Berestycki and Powell note “strict positivity of the measures with probability one” (Section 3.12, p. 113) and that “the tail at zero” of the total mass “decays faster than any polynomial” (p. 117).

See also [negative moments on balls in the martingale construction](kahane-martingale-chaos/gmc-ball-negative-moments.md).

## Sources

- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press, [Chapter 3](https://doi.org/10.1017/9781009405492.005); locators in the [authors’ February 2025 version](https://arxiv.org/abs/2404.16642v2): Section 3.2, (3.1)–(3.4) and (3.8)–(3.9), pp. 77–80, and Theorem 3.2, p. 81, for the setup and construction; Theorem 3.19, p. 95, and Theorem 3.42, pp. 116–117, with Lebesgue reference measure.
