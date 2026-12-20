# Completeness of continuous martingales in the terminal norm

Let $(\Omega,\mathcal F,\mathbb P)$ be a probability space with filtration $(\mathcal F_t)$ and let $0<T<\infty$. Use the completed filtration: at time $t$ include the events in $\mathcal F$ equal almost surely to some event in $\mathcal F_t$.

Consider real continuous martingales $X$ for this filtration on $[0,T]$ with $\sup_{t\le T}\mathbb E[X_t^2]<\infty$. Identify processes that agree at every time outside a single null set. This space is complete for the norm $\|X\|=(\mathbb E[X_T^2])^{1/2}$. More precisely, if $(X^{(n)})$ is Cauchy in this norm, there is a continuous martingale $X$ in the same space with

$$
\lim_{n\to\infty}\mathbb E\left[\sup_{0\le t\le T}|X^{(n)}_t-X_t|^2\right]=0.
$$

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md)
- [The space of $L^p$ functions](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Completeness of $L^p$](../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [Doob's continuous-time $L^2$ maximal inequality](../../martingales/doob-s-maximal-inequalities/lintegral-i-sup-sq-le-of-continuous.md)
- [First Borel–Cantelli lemma](../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Uniform limits of continuous functions are continuous](../../../Topology/uniform-spaces/uniform-limit-theorem.md)
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)

## Sources

- A. Eberle, [*Introduction to Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/IntroStoAn1819/IntroStochAnalysis201819.pdf#page=103), Bonn lecture notes, 15 April 2019, §5.1, pp. 99–100, the completed filtration and martingale norm, (5.8) and Lemma 5.2(ii) for continuous martingales on a finite interval.
