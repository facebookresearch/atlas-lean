# Small negative moments of subcritical Gaussian multiplicative chaos

There is an exponent $q_0<0$ depending only on the coupling $\gamma$ and dimension $d$ such that the mollified chaos mass of each nonempty open set has finite moments of orders in $[q_0,0]$.

Let $d$ be a positive integer, let $D \subset \mathbb R^d$ be a bounded domain, and let $h$ be a centered log-correlated Gaussian field on $D$ with covariance kernel

$$
K(x,y)=\log\frac{1}{|x-y|}+g(x,y).
$$

Assume that $g$ is continuous on $\overline D\times\overline D$ and that $\iint_{D\times D}K(x,y)f(x)f(y)\,dx\,dy>0$ for every nonzero smooth real test function $f$ of compact support in $D$.

Extend $h$ by zero outside $D$. Let $\theta$ be a Borel probability measure supported on the closed unit ball whose logarithmic potential $x\mapsto\int \log(1/|x-y|)\,\theta(dy)$ is continuous on the closed ball of radius $5$ centered at $0$. For $\varepsilon>0$, let $h_\varepsilon(x)$ be the field tested against the image of $\theta$ under $y\mapsto x+\varepsilon y$. Let $0\le\gamma<\sqrt{2d}$. Write $M_\gamma$ for the Lebesgue-reference chaos, defined for each Borel $S\subseteq D$ by the limit in probability

$$
M_\gamma(S)=\lim_{\varepsilon\downarrow0}\int_S\exp\left(\gamma h_\varepsilon(x)-\frac{\gamma^2}{2}\mathbb E[h_\varepsilon(x)^2]\right)\,dx.
$$

For a negative real exponent $q$, use $0^q=+\infty$ and take the expectation as the nonnegative extended integral over the underlying probability space. The zeroth power is the constant $1$, including at zero.

There is a $q_0<0$, depending only on $\gamma$ and $d$, such that for every nonempty open $U\subseteq D$ and every $q\in[q_0,0]$,

$$
\mathbb E[M_\gamma(U)^q]<\infty.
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

- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)
- [Tonelli's theorem](../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md)
- [Dominated convergence for nonnegative functions](../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Convergence in probability via subsequential almost-sure convergence](../../convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md)

## Expansion

Link the change of measure for rooted chaos (Theorem 3.16 and Corollaries 3.17–3.18), the positive-moment bound for a general reference measure satisfying the energy condition (3.6) (Proposition 3.37), and the energy and small-ball probability estimates (Lemma 3.38 and Corollary 3.39). Link Gaussian association for continuous fields of nonnegative covariance (Theorem 3.41), the Laplace-transform estimate (3.67), and the Gamma-integral representation of the inverse power used immediately after it.

## Sources

- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press, [Chapter 3](https://doi.org/10.1017/9781009405492.005); locators in the [authors’ February 2025 version](https://arxiv.org/abs/2404.16642v2): Section 3.2, (3.1)–(3.4) and (3.8)–(3.9), pp. 77–80, and Theorem 3.2, p. 81, for the setup and construction; Theorem 3.16 and Corollaries 3.17–3.18, Section 3.11, Proposition 3.37, p. 111, Lemma 3.38 and Corollary 3.39, pp. 113–114, and Proposition 3.40, pp. 115–116, including Theorem 3.41 and the displays after (3.67). The proof of Theorem 3.42, p. 117, applies Proposition 3.40 to positive-mass open restrictions on the whole interval $[q_0,0]$.
