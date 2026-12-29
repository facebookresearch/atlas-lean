# Centred conditional Hoeffding lemma

Let $X$ be a random variable with values in $[a, b]$ almost surely, for real numbers $a \le b$, let $\mathcal{G}$ be a sub-$\sigma$-algebra and $m = \mathbb{E}[X \mid \mathcal{G}]$. Then for every real $t$,

$$
\mathbb{E}\bigl[e^{t (X - m)} \,\big|\, \mathcal{G}\bigr] \le \exp\Bigl(\frac{t^2 (b - a)^2}{8}\Bigr) \quad \text{almost surely} .
$$

So $X - m$ is conditionally sub-Gaussian given $\mathcal{G}$ with variance proxy $(b - a)^2/4$, although it takes values in the interval $[a - m, b - m]$, which depends on the outcome. The
[conditional Hoeffding lemma](has-cond-subgaussian-mgf-of-mem-icc-of-c.md) treats a variable with values in a fixed interval and conditional mean $0$.

## Depends on

- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Hoeffding's lemma in centred exponential form](../../../ComputerScience/machine-learning/generalization-bounds-and-concentration/pac-bayes-bounds/integral-exp-mul-sub-le.md)

## Expansion

A good expansion adds the version for intervals with $\mathcal{G}$-measurable ends.

## Related topics

- [Azuma-Hoeffding inequality for adaptive processes with bounded conditional ranges](../adaptive-martingale-tail-bounds/azuma-hoeffding-bounded-conditional-ranges.md): bounded conditional ranges for discrete processes.

## Sources

- ATLAS, [Hoeffding's lemma in centred exponential form](../../../ComputerScience/machine-learning/generalization-bounds-and-concentration/pac-bayes-bounds/integral-exp-mul-sub-le.md), for the case without conditioning. The conditional form and its proof are derived here.
