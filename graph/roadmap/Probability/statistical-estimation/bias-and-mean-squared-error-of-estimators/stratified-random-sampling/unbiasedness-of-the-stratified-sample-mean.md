# Unbiasedness of the stratified sample mean

Let $U$ be a finite population of $N$ units with values $y_i \in \mathbb{R}$, [partitioned](../../../../SetTheory/sets-functions-relations/set-partition.md) into $H \ge 1$ strata $U_1, \dots, U_H$ (nonempty, pairwise disjoint, with union $U$) of sizes $N_h = |U_h|$, and let $n_1, \dots, n_H$ be integers with $1 \le n_h \le N_h$. Let $(S_1, \dots, S_H)$ be a [stratified random sample](stratified-random-sample.md) of sizes $n_1, \dots, n_H$, drawn without replacement, on a probability space $(\Omega, \mathcal F, P)$, and let $\bar y_{st} = \sum_{h=1}^H \frac{N_h}{N}\, \bar y_{S_h}$ be the [stratified sample mean](stratified-sample-mean.md). Then its [expected value](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md) is the [population mean](../../../nonparametric-survival/potential-outcomes-and-causal-identification/pop-mean.md):

$$E[\bar y_{st}] = \bar Y = \frac{1}{N} \sum_{i \in U} y_i .$$

## Depends on

- [Partition of a set into nonempty pairwise disjoint blocks](../../../../SetTheory/sets-functions-relations/set-partition.md)
- [Stratified random sample drawn without replacement](stratified-random-sample.md)
- [Stratified sample mean](stratified-sample-mean.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Mean of a finite population](../../../nonparametric-survival/potential-outcomes-and-causal-identification/pop-mean.md)

## Proof depends on

- [Functions of a finite-valued random variable are square integrable](../../../hypothesis-testing/score-wald-and-likelihood-ratio-tests/pearson-s-chi-square-goodness-of-fit-test/mem-lp-comp-of-discrete.md): each $\bar y_{S_h}$ is a function of $S_h$, a random element of the finite set of subsets of $U_h$, so it is square integrable.
- [$L^q \subseteq L^p$ for a finite measure and $p \le q$](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md): with $p = 1$ and $q = 2$, each $\bar y_{S_h}$ is integrable.
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): applied over the $H$ terms, $E[\bar y_{st}] = \sum_h E[\frac{N_h}{N}\bar y_{S_h}]$.
- [Homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md): $E[\frac{N_h}{N}\bar y_{S_h}] = \frac{N_h}{N}\, E[\bar y_{S_h}]$.
- [Expectation of a function of a finite-valued random variable](../../../hypothesis-testing/score-wald-and-likelihood-ratio-tests/pearson-s-chi-square-goodness-of-fit-test/integral-comp-eq-sum-of-measure-real-pre.md): $E[\bar y_{S_h}] = \binom{N_h}{n_h}^{-1} \sum_{|s| = n_h} \bar y_s$, with the sum over the subsets $s \subseteq U_h$ of $n_h$ units.
- [Expectation of a statistic under complete randomization](../../../nonparametric-survival/potential-outcomes-and-causal-identification/rand-exp.md): that average is the expectation of the sample mean under simple random sampling of $n_h$ units of $U_h$.
- [Unbiasedness of the sample mean under simple random sampling](../../finite-population-survey-sampling/rand-exp-sample-mean.md): applied to the population $U_h$, that expectation is $\bar Y_h = \frac{1}{N_h}\sum_{i \in U_h} y_i$.
- [The population mean is the weighted mean of the stratum means](population-mean-as-weighted-stratum-means.md): $\sum_h \frac{N_h}{N}\, \bar Y_h = \bar Y$.

## Sources

- Shalabh, *Sampling Theory*, Chapter 4, *Stratified Sampling*, lecture notes, Department of Mathematics and Statistics, IIT Kanpur, [PDF of 5 August 2026](https://web.archive.org/web/20261020180645/https://home.iitk.ac.in/~shalab/sampling/chapter4-sampling-stratified-sampling.pdf#page=4), pp. 4–5 (each stratum sample mean is unbiased for its stratum mean under simple random sampling, $E(\bar y_i) = \bar Y_i$, and then $E(\bar y_{st}) = \frac{1}{N}\sum_i N_i E(\bar y_i) = \frac{1}{N}\sum_i N_i \bar Y_i = \bar Y$).
- C. L. Williams, *MthSc 406: Sampling Theory and Methods*, chapter 6, *Stratified sampling*, lecture slides, Clemson University, Spring 2008, <http://cecas.clemson.edu/~calvinw/MthSc406/pdf/MthSc406IntroChapter6.pdf>, slides 9–10 (the stratified estimators of the population mean and total are unbiased, with $E(\bar x_{str}) = \bar X$).
