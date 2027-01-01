# Sequential sample size from a nonnegative U-statistic

Let $X_1,X_2,\ldots$ be i.i.d. real random variables on a probability space. Let $h:\mathbb R^2\to[0,\infty)$
be symmetric and Borel measurable, with $0<\theta=\mathbb E h(X_1,X_2)<\infty$. For $n\ge 2$ let

$$
U_n=\binom{n}{2}^{-1}\sum_{1\le i<j\le n}h(X_i,X_j).
$$

Fix an integer $n_0\ge 2$ and deterministic sequences $a_n>0$ and $r_n>0$ with $a_n\to a\in(0,\infty)$
and $r_n\to 0$. For $d>0$ define the sample size

$$
T_d=\inf\{n\ge n_0 : d^2 n\ge a_n^2(U_n+r_n)\},\qquad \inf\varnothing=+\infty.
$$

Almost surely $U_n\to\theta$, $T_d$ is finite for every $d>0$, and

$$
d^2 T_d\longrightarrow a^2\theta\qquad(d\downarrow 0).
$$

For every real $p>1$ such that $\mathbb E[h(X_1,X_2)^p]<\infty$,

$$
\mathbb E\!\left[\left(\sup_{n\ge 2} U_n\right)^p\right]
\le \left(\frac{p}{p-1}\right)^p\mathbb E[h(X_1,X_2)^p].
$$

If such a $p$ exists, the family $\{d^2 T_d:0<d\le 1\}$ is uniformly integrable and
$d^2\mathbb E T_d\to a^2\theta$ as $d\downarrow 0$. For integrability statements take $T_d$ to be zero
on the null event of no crossing. For the variance kernel $h(x,y)=(x-y)^2/2$, it suffices to assume
$\mathbb E|X_1|^{2p}<\infty$ for the moment bound and the conclusions about integrability and expectation.

## Expansion

Separate the strong law for the pair averages, the maximal moment bound and the first-crossing
estimate for a positive boundary that converges along each sample path.

## Depends on

- [Independent random variables](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Equality in distribution](../../../foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Expected value](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [U-statistic](../../../nonparametric-survival/u-statistics/u-statistic.md)
- [Sample variance as a U-statistic](sample-variance-as-u-statistic.md)
- [Uniform integrability](../../../martingales/uniform-integrability/uniform-integrability.md)

## Proof depends on

- [Order-two U-statistics form a reverse martingale](reverse-martingale-of-order-two-u-statistics.md)
- [Almost sure convergence of backwards martingales](../../../martingales/backwards-martingales-and-l-vy-s-downward-theore/backwards-martingale-ae-tendsto.md)
- [Integrals of conditional expectations on conditioning events](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Hewitt–Savage zero–one law for i.i.d. sequences](../../../foundations/independence-and-zero-one-laws/hewitt-savage-zero-one-law/hewitt-savage-zero-one-2.md)
- [Conditioning a backwards martingale on the next level](../../../martingales/backwards-martingales-and-l-vy-s-downward-theore/cond-exp-succ-ae-eq.md)
- [Doob's $L^p$ maximal inequality](../../../martingales/doob-s-lp-maximal-inequality/doob-lp-maximal-inequality.md)
- [Monotone convergence for suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Thomas S. Ferguson, [*U-Statistics*](https://www.math.ucla.edu/~tom/Stat200C/Ustat.pdf), UCLA, Statistics 200C, Spring 2005, §1, Definition 2 and (3)–(4), pp. 1–2, and §2, Example 1, (7)–(8), pp. 2–3, for the U-statistic normalization and variance kernel only. The result is derived here.
