# Nishimori identity for Bayes-optimal planted inference

In any well-specified Bayesian inference model $(X^*, Y)$, the planted ground truth $X^*$ is conditionally exchangeable with independent samples $X^{(1)}, \dots, X^{(k)}$ drawn from the exact posterior $P(X \mid Y)$, forcing exact replica-to-signal overlap symmetry.

Let $(\mathcal{X}, \mathcal{A})$ and $(\mathcal{Y}, \mathcal{B})$ be standard Borel spaces, let $P_X$ be a prior probability measure on $\mathcal{X}$, and let $P_{Y \mid X}$ be a Markov kernel from $\mathcal{X}$ to $\mathcal{Y}$. Draw $(X^*, Y) \sim P_X \otimes P_{Y \mid X}$, and let $P_{X \mid Y}(\cdot \mid y)$ denote a regular conditional distribution (the exact Bayes posterior) of $X^*$ given $Y = y$. Conditionally on $Y$, draw independent *posterior replicas* $X^{(1)}, X^{(2)}, \dots, X^{(k+1)} \stackrel{\text{i.i.d.}}{\sim} P_{X \mid Y}(\cdot \mid Y)$, conditionally independent of $X^*$ given $Y$.

**Theorem (Nishimori Identity; Nishimori, 2001; Lelarge–Miolane, 2019, Proposition 16).**

1. (Exact joint exchangeability of ground truth and posterior replicas.) For every integer $k \ge 1$,

$$
\bigl(Y,\, X^*,\, X^{(1)},\, \dots,\, X^{(k)}\bigr) \;\stackrel{d}{=}\; \bigl(Y,\, X^{(k + 1)},\, X^{(1)},\, \dots,\, X^{(k)}\bigr).
$$

Equivalently, for every bounded (or nonnegative) measurable test function $g : \mathcal{Y} \times \mathcal{X}^{k + 1} \to \mathbb{R}$,

$$
\mathbb{E}\Bigl[\bigl\langle g(Y, X^*, X^{(1)}, \dots, X^{(k)}) \bigr\rangle\Bigr]
= \mathbb{E}\Bigl[\bigl\langle g(Y, X^{(k + 1)}, X^{(1)}, \dots, X^{(k)}) \bigr\rangle\Bigr],
$$

where $\langle \cdot \rangle$ denotes expectation over the posterior replicas $(X^{(1)}, \dots, X^{(k+1)})$ given $Y$.

2. (Overlap symmetry and MMSE identity.) For any square-integrable feature map $\phi : \mathcal{X} \to \mathbb{R}^d$ with posterior mean $\hat{\phi}(Y) := \mathbb{E}[\phi(X^*) \mid Y] = \langle \phi(X^{(1)}) \rangle$, taking $k = 1$ gives

$$
\mathbb{E}\bigl[\langle \phi(X^*),\, \phi(X^{(1)}) \rangle\bigr]
= \mathbb{E}\bigl[\langle \phi(X^{(1)}),\, \phi(X^{(2)}) \rangle\bigr]
= \mathbb{E}\bigl[\|\hat{\phi}(Y)\|_2^2\bigr],
$$

$$
\operatorname{MMSE}\bigl(\phi(X^*) \mid Y\bigr) := \mathbb{E}\bigl[\|\phi(X^*) - \hat{\phi}(Y)\|_2^2\bigr]
= \mathbb{E}\bigl[\|\phi(X^*)\|_2^2\bigr] - \mathbb{E}\bigl[\langle \phi(X^{(1)}),\, \phi(X^{(2)}) \rangle\bigr].
$$

Because $X^*$ and $X^{(1)}$ are exchangeable given $Y$, Bayes-optimal inference operates on the *Nishimori line*, where signal–replica overlaps have the exact same joint moments as replica–replica overlaps; combined with side-channel perturbation and overlap concentration (as in Barbier–Macris adaptive interpolation), this symmetry enables replica-symmetric free-entropy proofs.

## Depends on

- [The conditional distribution kernel is a regular conditional distribution](../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/cond-distrib-is-regular-conditional-dist.md): regular conditional distribution kernel $P_{X \mid Y}$
- [The conditional mean minimizes the expected squared error](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation-as-the-best-predictor/integral-sq-sub-cond-exp-le.md): conditional expectation as the minimum mean-square-error predictor

## Proof depends on

- [The conditional distribution kernel is a regular conditional distribution](../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/cond-distrib-is-regular-conditional-dist.md): disintegration of the joint law of $(Y, X^*, X^{(1)}, \dots, X^{(k)})$ into the marginal law of $Y$ times $P_{X \mid Y}^{\otimes (k+1)}$
- [The conditional mean minimizes the expected squared error](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation-as-the-best-predictor/integral-sq-sub-cond-exp-le.md): orthogonality of $\phi(X^*) - \hat{\phi}(Y)$ to $\hat{\phi}(Y)$

## Sources

- H. Nishimori, *Statistical Physics of Spin Glasses and Information Processing: An Introduction*, Oxford University Press, 2001, Chapter 4, [doi:10.1093/acprof:oso/9780198509417.001.0001](https://doi.org/10.1093/acprof:oso/9780198509417.001.0001).
- M. Lelarge and L. Miolane, "Fundamental limits of symmetric low-rank matrix estimation", *Probability Theory and Related Fields* 173 (2019), 859–929, Proposition 16, [doi:10.1007/s00440-018-0845-x](https://doi.org/10.1007/s00440-018-0845-x).
