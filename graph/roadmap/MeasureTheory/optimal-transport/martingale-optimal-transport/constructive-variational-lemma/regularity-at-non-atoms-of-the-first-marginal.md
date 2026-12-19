# Regularity at non-atoms of the first marginal

Let $\pi$ be a [probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathbb R^2$ with first marginal $\mu$, let $F_\mu$ be its cumulative [distribution function](../../../../Probability/convergence-of-measures/helly-s-selection-theorem/is-distribution-function.md), and let $G_\mu$ be its [quantile function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md). Fix a [quantile lift](quantile-lift-of-a-transport-plan.md) $\tilde\pi$ and its disintegration $(\tilde\pi_s)_{s\in[0,1]}$. Fix a full-Lebesgue-measure set $R\subseteq(0,1)$ such that for every $s \in R$, every rational semiopen interval $B$ and all sequences $a_n, b_n \to s$ with $a_n \le s < b_n$ or $a_n < s \le b_n$, $\frac{1}{b_n - a_n} \int_{a_n}^{b_n} |\tilde\pi_t(B) - \tilde\pi_s(B)|\,dt \to 0$, where a *rational semiopen interval* is an interval $]q, q']$ or $]-\infty, q']$ with $q, q' \in \mathbb Q \cup \{\pm\infty\}$ (Beiglböck and Juillet, 2016, Appendix B.1, (36)–(38)), let $D$ be the [exceptional set of quantile parameters](exceptional-parameters-of-the-quantile-function.md), and put $S=G_\mu(R\setminus D)$. Let $(\pi_t)_{t\in\mathbb R}$ be the family of measures given by the [quantile formula for conditional laws](quantile-formula-for-conditional-laws.md).

Let $x\in S$ satisfy $\mu(\{x\})=0$. Then for every rational semiopen interval $B$ and every sequence $N_n=[x-\varepsilon_n,x+\varepsilon_n]$ with $\varepsilon_n>0$ and $\varepsilon_n\downarrow0$,

$$
\lim_{n\to\infty}\frac{1}{\mu(N_n)}\int_{N_n}|\pi_t(B)-\pi_x(B)|\,d\mu(t)=0.
$$

## Depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Exceptional parameters of the quantile function](exceptional-parameters-of-the-quantile-function.md)
- [Quantile lift of a transport plan](quantile-lift-of-a-transport-plan.md)
- [Quantile formula for conditional laws](quantile-formula-for-conditional-laws.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Distribution function](../../../../Probability/convergence-of-measures/helly-s-selection-theorem/is-distribution-function.md)

## Proof depends on

- [Continuity of the quantile function off its exceptional parameters](quantile-representation-and-exceptional-parameters.md)
- [Monotonicity of the quantile function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-mono-on.md)
- [Jensen's inequality](../../../integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [Lebesgue points of kernels on the unit interval](lebesgue-points-of-kernels-on-the-unit-interval.md)
- [The quantile function as a generalized inverse of the cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md)
- [Regular set from a quantile lift](regular-set-from-a-quantile-lift.md)

## Expansion

- Prove that $F_\mu(G_\mu(s))=s$ for $\lambda$-almost every $s\in[0,1]$ with $\mu(\{G_\mu(s)\})=0$ (Beiglböck and Juillet, 2016, Appendix B.1, proof of Lemma B.2, property (ii)).
- Prove that $F_\mu(x)=s_0$ for every $s_0\in R\setminus D$ with $G_\mu(s_0)=x$ (Beiglböck and Juillet, 2016, Appendix B.1, proof of Lemma B.2, property (ii)).

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.1, proof of Lemma B.2, non-atomic case, equation (40) and properties (i)–(ii).
