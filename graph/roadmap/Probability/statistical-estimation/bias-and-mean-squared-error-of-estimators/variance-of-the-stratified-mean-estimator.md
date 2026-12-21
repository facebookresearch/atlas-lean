# Variance of the stratified sample mean

A finite population is partitioned into $H \ge 1$ strata $h = 1, \dots, H$ of sizes $N_h \ge 1$, $N = \sum_h N_h$, with stratum means $\bar Y_h$ and variances $S_h^2 = \sum_{i \in h}(y_i - \bar Y_h)^2/(N_h - 1)$ ($S_h^2 = 0$ when $N_h = 1$). From each stratum draw a simple random sample without replacement of size $n_h$, $1 \le n_h \le N_h$, independently across strata. The stratified estimator $\bar y_{st} = \sum_h (N_h/N)\bar y_h$ is unbiased for the population mean and $\operatorname{Var}(\bar y_{st}) = \sum_h (N_h/N)^2(1 - n_h/N_h)S_h^2/n_h$. Choosing the $n_h$ (for example Neyman allocation $n_h \propto N_hS_h$ before rounding to integers) is a separate statement.

## Depends on

- [Stratified random sample drawn without replacement](stratified-random-sampling/stratified-random-sample.md)
- [Stratified sample mean](stratified-random-sampling/stratified-sample-mean.md)
- [Partition of a set into nonempty pairwise disjoint blocks](../../../SetTheory/sets-functions-relations/set-partition.md)
- [Mean of a finite population](../../nonparametric-survival/potential-outcomes-and-causal-identification/pop-mean.md)
- [Variance of a finite population](../../nonparametric-survival/potential-outcomes-and-causal-identification/pop-var.md)
- [Sample mean over a set of units](../../nonparametric-survival/potential-outcomes-and-causal-identification/sample-mean.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Variance of a real random variable](../../moments/variances-and-covariances/variance-of-a-real-random-variable.md)

## Proof depends on

- [Unbiasedness of the stratified sample mean](stratified-random-sampling/unbiasedness-of-the-stratified-sample-mean.md): $E[\bar y_{st}] = \bar Y$.
- [Variance of the stratified sample mean as a weighted sum over strata](stratified-random-sampling/variance-of-the-stratified-sample-mean-over-strata.md): $\operatorname{Var}(\bar y_{st}) = \sum_h (N_h/N)^2 \operatorname{Var}(\bar y_h)$.
- [Expectation of a function of a finite-valued random variable](../../hypothesis-testing/score-wald-and-likelihood-ratio-tests/pearson-s-chi-square-goodness-of-fit-test/integral-comp-eq-sum-of-measure-real-pre.md): the expectations of $\bar y_h$ and of $(\bar y_h - \bar Y_h)^2$ are their averages over the $\binom{N_h}{n_h}$ samples of $n_h$ units of stratum $h$.
- [Unbiasedness of the sample mean under simple random sampling](../finite-population-survey-sampling/rand-exp-sample-mean.md): applied to stratum $h$, $E[\bar y_h] = \bar Y_h$, so that $\operatorname{Var}(\bar y_h) = E[(\bar y_h - \bar Y_h)^2]$.
- [Variance of the sample mean under simple random sampling](../finite-population-survey-sampling/rand-exp-sq-sample-mean-sub-pop-mean.md): applied to stratum $h$, $E[(\bar y_h - \bar Y_h)^2] = (1 - n_h/N_h)S_h^2/n_h$.
- [Variance as the integral of the squared deviation](../../moments/variances-and-covariances/variance-as-the-integral-of-the-squared-deviation.md): applied to the finite-valued $\bar y_h$, $\operatorname{Var}(\bar y_h) = E\big[(\bar y_h - E\bar y_h)^2\big]$.

## Expansion

A sound expansion adds the following.

- A settled source for the variance formula as stated, single-unit strata included. The sources read define $S_h^2$ with divisor $N_h - 1$ and do not treat a stratum of one unit ($N_h = 1$, so $n_h = 1$), for which the statement above takes $S_h^2 = 0$. Leads: W. G. Cochran, *Sampling Techniques*, 3rd ed., Wiley, 1977, Chapter 5, and S. L. Lohr, *Sampling: Design and Analysis*, Chapter 3 (neither read); the page *Variance of the sample mean under simple random sampling*, whose Lean proof covers a population of one unit with the convention $S^2 = 0$.

## Sources

- C. L. Williams, *MthSc 406: Sampling Theory and Methods*, chapter 6, *Stratified sampling*, Clemson University, <http://cecas.clemson.edu/~calvinw/MthSc406/pdf/MthSc406IntroChapter6.pdf>, standard error of the stratified mean (slides 9–10, Spring 2008)
- Shalabh, *Sampling Theory*, Chapter 4, *Stratified Sampling*, lecture notes, Department of Mathematics and Statistics, IIT Kanpur, [PDF of 5 August 2026](https://web.archive.org/web/20261020180645/https://home.iitk.ac.in/~shalab/sampling/chapter4-sampling-stratified-sampling.pdf#page=4), pp. 4–5 (unbiasedness of $\bar y_{st}$, and $\operatorname{Var}(\bar y_{st}) = \sum_i w_i^2 (1 - n_i/N_i) S_i^2/n_i$ with $S_i^2$ of divisor $N_i - 1$)
