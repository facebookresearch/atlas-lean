# Bootstrap limit for squared distance to a measure

Let $P$ be a compactly supported Borel probability measure on $\mathbb R^d$, let $X\subset\mathbb R^d$ be a nonempty compact domain and fix $0<m<1$. For $x\in X$ write

$$F_x(t)=P\{y:\|y-x\|_2^2\le t\},\qquad q_x=\inf\{t:F_x(t)\ge m\}.$$

Let $\delta,\widehat\delta,\widehat\delta^*$ be the distance-to-a-measure functions at mass $m$ for $P$, the empirical law of $n$ independent observations from $P$, and the empirical law of $n$ conditionally independent draws from the latter law.

Assume $F_x$ is differentiable at $q_x$ for every $x\in X$. Suppose there are constants $c,\eta_0>0$ such that for every $x\in X$ and every $|u|\le\eta_0$,

$$
|F_x(q_x+u)-m|\ge c|u|.
$$

Then, as $n\to\infty$, the conditional law given the sample of

$$
\sqrt n\,\|(\widehat\delta^*)^2-\widehat\delta^2\|_{\infty,X}
$$

converges weakly in probability to the same limit as the unconditional law of $\sqrt n\,\|\widehat\delta^2-\delta^2\|_{\infty,X}$. Here $\|f\|_{\infty,X}=\sup_{x\in X}|f(x)|$. Equivalently, for each bounded continuous real test function, the conditional expectation of the test function of the bootstrap statistic converges in probability to its integral against that limiting law.

## Depends on

- [Distance-to-a-measure function](distance-to-a-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Empirical measure of a sample](../../../../Probability/large-deviations/sanov-s-theorem/sample-empirical-measure.md)
- [Canonical bootstrap coupling](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-clt/bootstrap-measure.md)
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Convergence in distribution through bounded continuous functions](../../../../Probability/convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)

## Proof depends on

- [Empirical Process](../../../../Probability/central-limit-theorems/donsker-conditions-under-uniform-bracketing-entr/empirical-process.md)

## Expansion

Derive the uniform estimate for perturbed quantiles in Lemma 15, (33), allowing the displacement to vary with $x$. Separate the empirical process on balls, differentiability of the squared distance functional and the conditional delta method. No quantile or band for the unsquared function is asserted.

## Sources

- F. Chazal, B. T. Fasy, F. Lecci, B. Michel, A. Rinaldo, and L. Wasserman, [*Robust topological inference: distance to a measure and kernel distance*](https://www.jmlr.org/papers/volume18/15-484/15-484.pdf), *Journal of Machine Learning Research* 18(159) (2018), §2.2, (8) and Lemma 2, p. 7, §4, Theorem 12, (24), Remark 13, pp. 16–17, and Lemma 15, (32)–(35), p. 21, for the squared-distance limit and the inverse estimate. The uniform local lower bound used here implies condition (24) of Theorem 12 and also applies to displacements varying with $x$.
