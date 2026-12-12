# Positive moments of subcritical Gaussian multiplicative chaos

For $0<\gamma<\min(2,\sqrt{2d})$, the mass of an open set under mollified Gaussian multiplicative chaos has finite moments of orders $0<q<2d/\gamma^2$.

Let $d$ be a positive integer, let $D \subset \mathbb R^d$ be a bounded domain, and let $h$ be a centered log-correlated Gaussian field on $D$ with covariance kernel

$$
K(x,y)=\log\frac{1}{|x-y|}+g(x,y).
$$

Assume that $g$ is continuous on $\overline D\times\overline D$ and that $\iint_{D\times D}K(x,y)f(x)f(y)\,dx\,dy>0$ for every nonzero smooth real test function $f$ of compact support in $D$.

Extend $h$ by zero outside $D$. Let $\theta$ be a Borel probability measure supported on the closed unit ball whose logarithmic potential $x\mapsto\int \log(1/|x-y|)\,\theta(dy)$ is continuous on the closed ball of radius $5$ centered at $0$. For $\varepsilon>0$, let $h_\varepsilon(x)$ be the field tested against the image of $\theta$ under $y\mapsto x+\varepsilon y$. Let $0<\gamma<2$ with $\gamma<\sqrt{2d}$. Write $M_\gamma$ for the Lebesgue-reference chaos, defined for each Borel $S\subseteq D$ by the limit in probability

$$
M_\gamma(S)=\lim_{\varepsilon\downarrow0}\int_S\exp\left(\gamma h_\varepsilon(x)-\frac{\gamma^2}{2}\mathbb E[h_\varepsilon(x)^2]\right)\,dx.
$$

Then for every open $S\subseteq D$, including $S=D$ and $S=\varnothing$, and every $0<q<2d/\gamma^2$,

$$
\mathbb E[M_\gamma(S)^q]<\infty.
$$

## Depends on

- [Log-correlated Gaussian field](log-correlated-gaussian-field.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Real logarithm on positive arguments](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Real power](../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Nonnegative Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Push-forward of a probability measure](../../foundations/probability-measures/probability-measure-map.md)
- [Convergence in probability](../../convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md)
- [Real exponential](../../../Analysis/special-functions/elementary-transcendental-functions/real-exponential-power-series.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)
- [Kahane's convexity inequality for Gaussian multiplicative chaos](kahane-convexity-inequality.md)
- [Uniform integrability](../../martingales/uniform-integrability/uniform-integrability.md)
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Convergence in probability via subsequential almost-sure convergence](../../convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md)

## Expansion

Link the exactly scale-invariant centered Gaussian cutoffs (Theorem 3.23, (3.44) for $0<\lambda<1$ and covariance estimate (3.45)), the covariance estimate for the original mollified field (Lemma 3.6, (3.13)), and the comparison and small-ball moment scaling estimates (3.52)–(3.55). Link the diagonal and separated-cube moment bounds in Lemmas 3.31–3.33.

## Remarks

[Positive moments on compact sets in the martingale construction](kahane-martingale-chaos/gmc-compact-positive-moments.md) and [negative moments on balls in that construction](kahane-martingale-chaos/gmc-ball-negative-moments.md) are separate statements.

## Sources

- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press, [Chapter 3](https://doi.org/10.1017/9781009405492.005); locators in the [authors’ February 2025 version](https://arxiv.org/abs/2404.16642v2): Section 3.2, (3.1)–(3.4) and (3.8)–(3.9), pp. 77–80, and Theorem 3.2, p. 81, for the setup and construction; Lemma 3.6, (3.13), p. 83, Theorem 3.23, p. 100, (3.52)–(3.55), pp. 103–104, and Theorem 3.30 and Lemmas 3.31–3.33, pp. 104–108.
