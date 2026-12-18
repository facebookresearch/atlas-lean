# Bootstrap limit for squared distance to a measure

Let $P$ be a compactly supported Borel probability measure on $\mathbb R^d$, let $X\subset\mathbb R^d$ be a compact domain and fix $0<m<1$. For $x\in X$ write

$$F_x(t)=P\{y:\|y-x\|_2^2\le t\},\qquad q_x=\inf\{t:F_x(t)\ge m\}.$$

Assume $F_x$ is differentiable at $q_x$ for every $x$ and impose the uniform inverse control at $m$ of Chazal et al., §4, (24): for some $C>0$, for small real $\eta$ and $\varepsilon>0$,

$$\sup_{x\in X}|F_x(q_x)-F_x(q_x+\eta)|<\varepsilon\quad\Longrightarrow\quad |\eta|<C\varepsilon.$$

Use the uniform lower derivative requirement in Remark 13: $\inf_{x\in X} F_x'(q_x)>0$.

Let $\delta,\widehat\delta,\widehat\delta^*$ be the distance-to-a-measure functions at mass $m$ for $P$, the empirical law of $n$ independent observations from $P$, and the empirical law of $n$ conditionally independent draws from the latter law. With the supremum norm on $X$, the conditional distribution given the observations of

$$\sqrt n\,\| (\widehat\delta^*)^2-\widehat\delta^2\|_{\infty,X}$$

converges weakly in probability to the same limit as the unconditional law of $\sqrt n\,\|\widehat\delta^2-\delta^2\|_{\infty,X}$.

## Depends on

- [Distance-to-a-measure function](distance-to-a-measure.md)
- [Independent random variables](../../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Empirical measure of a sample](../../../../Probability/large-deviations/sanov-s-theorem/sample-empirical-measure.md)
- [Canonical bootstrap coupling](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-clt/bootstrap-measure.md)
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)

## Proof depends on

- [Empirical Process](../../../../Probability/central-limit-theorems/donsker-conditions-under-uniform-bracketing-entr/empirical-process.md)

## Expansion

Separate the empirical process on closed balls, differentiability of the squared distance functional and the conditional delta method. Reconcile the supremum in (24) with the pointwise uniform control used in Lemma 15. A quantile or a band for the unsquared function requires a separate argument.

## Sources

- F. Chazal, B. T. Fasy, F. Lecci, B. Michel, A. Rinaldo, and L. Wasserman, [*Robust topological inference: distance to a measure and kernel distance*](https://www.jmlr.org/papers/volume18/15-484/15-484.pdf), *Journal of Machine Learning Research* 18(159) (2018), §2.2, (8) and Lemma 2, p. 7, §4, Theorem 12, (24), Remark 13 and the functional delta method, pp. 16–17, and the squared-distance sets in the proof, pp. 18–20.
