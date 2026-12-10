# Universally measurable stochastic kernels

Let $X$ and $Y$ be Polish spaces, and give the set $\mathcal P(Y)$ of Borel [probability measures](../../../Probability/foundations/probability-measures/is-probability-measure.md) on $Y$ the weak topology, the weakest topology for which $p \mapsto \int f \, dp$ is continuous for every bounded continuous $f : Y \to \mathbb R$; by [the Polish-space page](../space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md), $\mathcal P(Y)$ is a Polish space. A *stochastic kernel* on $Y$ given $X$ is a family $q(dy \mid x)$, $x \in X$, of elements of $\mathcal P(Y)$, that is, a map $\gamma : X \to \mathcal P(Y)$, $\gamma(x) = q(dy \mid x)$. It is *Borel-measurable* if $\gamma$ is measurable for the Borel σ-algebras of $X$ and $\mathcal P(Y)$, and *universally measurable* if $\gamma$ is a [universally measurable map](universal-sigma-algebra.md) into the Polish space $\mathcal P(Y)$.

## Depends on

- [Universal σ-algebra and universally measurable maps](universal-sigma-algebra.md)
- [Probability measures on a Polish space form a Polish space](../space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.4.3, Definition 7.12 (stochastic kernels and their $\mathcal F$-measurability, stated there for separable metrizable $X$ and $Y$), and Section 7.7, Lemma 7.28 (universally measurable kernels on Borel spaces).
