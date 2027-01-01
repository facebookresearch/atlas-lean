# Bootstrap process limit for squared distance to a measure

Let $P$ be a compactly supported Borel probability on $\mathbb R^d$, let $X\subseteq\mathbb R^d$ be nonempty and compact and fix $0\lt m\lt1$. For a compactly supported probability $Q$ put

$$
F_{Q,x}(t)=Q\{y:\|y-x\|_2^2\le t\},\qquad
\delta_Q(x)^2=\frac1m\int_0^m F_{Q,x}^{-1}(u)\,du,
$$

using the lower quantile $H^{-1}(u)=\inf\{t:H(t)\ge u\}$ for $0\lt u\lt1$. Write $F_x=F_{P,x}$ and $q_x=F_x^{-1}(m)$. Assume that $F_x$ is differentiable at $q_x$ for every $x\in X$ and that some $c,\eta_0>0$ satisfy

$$
|F_x(q_x+u)-m|\ge c|u|\qquad (x\in X,\ |u|\le\eta_0).
$$

Let $P_n$ be the empirical law of $n\ge1$ independent observations with common law $P$, and $P_n^*$ the empirical law of $n$ conditionally independent draws from $P_n$ given those observations. Set $\delta=\delta_P$, $\widehat\delta=\delta_{P_n}$ and $\widehat\delta^*=\delta_{P_n^*}$. With $\|h\|_{\infty,X}=\sup_{x\in X}|h(x)|$, define

$$
T_n=\sqrt n\,\|\widehat\delta^2-\delta^2\|_{\infty,X},\qquad
T_n^*=\sqrt n\,\|(\widehat\delta^*)^2-\widehat\delta^2\|_{\infty,X}.
$$

There is a probability law $L$ on $[0,\infty)$ such that the law of $T_n$ converges weakly to $L$ and the conditional law of $T_n^*$ given the sample converges weakly in probability to $L$. Explicitly, for every bounded continuous $f:\mathbb R\to\mathbb R$,

$$
\mathbb E f(T_n)\longrightarrow\int f\,dL,\qquad
\mathbb E\bigl[f(T_n^*)\mid\text{sample}\bigr]\xrightarrow{\mathbb P}\int f\,dL.
$$

This is a weak limit for the squared distances. It does not assert convergence of critical values or a confidence band for the unsquared distance.

## Depends on

- [Distance-to-a-measure function](distance-to-a-measure.md)
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Empirical measure of a sample](../../../../Probability/large-deviations/sanov-s-theorem/sample-empirical-measure.md)
- [Canonical bootstrap coupling](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-clt/bootstrap-measure.md)
- [Convergence in distribution through bounded continuous functions](../../../../Probability/convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)
- [Convergence in probability via subsequential a.s. convergence](../../../../Probability/convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md)

## Proof depends on

- [Uniform inverse and first variation for trimmed squared distances](uniform-inverse-and-first-variation-for-trimmed-squared-distances.md)
- [Empirical distribution function of a finite sample](../../../../Probability/nonparametric-survival/glivenko-cantelli-theorem/emp-cdf.md)
- [Measurability of the uniform deviation event](../../../../Probability/nonparametric-survival/glivenko-cantelli-theorem/measurable-set-uniform-deviation.md)
- [Inverse transform sampling](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/inverse-transform-sampling/map-cdf-quantile-restrict-icc.md)
- [Distribution-free reduction of the Kolmogorov–Smirnov distance by quantile coupling](../../../../Probability/nonparametric-survival/glivenko-cantelli-theorem/ks-reduction-quantile-coupling-emp-cdf.md)
- [Empirical Process](../../../../Probability/central-limit-theorems/donsker-conditions-under-uniform-bracketing-entr/empirical-process.md)
- [Hoeffding's inequality](../../../../Probability/central-limit-theorems/donsker-conditions-under-uniform-bracketing-entr/measure-le-abs-empirical-process-le.md)
- [First Borel–Cantelli lemma for outer measures](../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Multivariate central limit theorem with a constructed limit](../../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/exists-tendsto-in-distribution-inv-sqrt.md)
- [Bootstrap of the mean in $\mathbb R^k$](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-tendsto-multivariate-gaus.md)
- [Kolmogorov extension theorem](../../../../Probability/foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)
- [Continuous mapping theorem on a Polish space](../../../../Probability/convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous-2.md)
- [Portmanteau: lower bound on open sets](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/portmanteau-lower-bound-on-open-sets.md)
- [Portmanteau: weak convergence from lower bounds on open sets](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/portmanteau-converse-from-open-sets.md)

## Expansion

- Control empirical and conditional bootstrap ball probabilities at finitely many centers, then extend the linearization remainder to $X$.
- Pass from conditional convergence of finite vectors to the supremum using bounds on increments over successive nets.

## Sources

- F. Chazal, B. T. Fasy, F. Lecci, B. Michel, A. Rinaldo, and L. Wasserman, [*Robust topological inference: distance to a measure and kernel distance*](https://www.jmlr.org/papers/volume18/15-484/15-484.pdf), *Journal of Machine Learning Research* 18(159) (2018), §2.2, (8) and Lemma 2, p. 7 (not read; unverified), for the distance convention; §4, Theorem 12, (24), Remark 13, pp. 16–17 (not read; unverified), for the squared-distance limit context.
- The main result is derived here.
