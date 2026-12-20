# Variance of the stratified sample mean as a weighted sum over strata

Let $U$ be a finite population of $N$ units with values $y_i \in \mathbb{R}$, [partitioned](../../../../SetTheory/sets-functions-relations/set-partition.md) into $H \ge 1$ strata $U_1, \dots, U_H$ (nonempty, pairwise disjoint, with union $U$) of sizes $N_h = |U_h|$, and let $n_1, \dots, n_H$ be integers with $1 \le n_h \le N_h$. Let $(S_1, \dots, S_H)$ be a [stratified random sample](stratified-random-sample.md) of sizes $n_1, \dots, n_H$, drawn without replacement, on a probability space $(\Omega, \mathcal F, P)$, and let $\bar y_{st} = \sum_{h=1}^H \frac{N_h}{N}\, \bar y_{S_h}$ be the [stratified sample mean](stratified-sample-mean.md). Write $\operatorname{Var}(Z) = E\big[(Z - EZ)^2\big]$ for the variance of a random variable $Z$, with $E$ the [expected value](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md). Then

$$\operatorname{Var}(\bar y_{st}) = \sum_{h=1}^H \Big(\frac{N_h}{N}\Big)^2 \operatorname{Var}(\bar y_{S_h}).$$

## Depends on

- [Partition of a set into nonempty pairwise disjoint blocks](../../../../SetTheory/sets-functions-relations/set-partition.md)
- [Stratified random sample drawn without replacement](stratified-random-sample.md)
- [Stratified sample mean](stratified-sample-mean.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Functions of a finite-valued random variable are square integrable](../../../hypothesis-testing/score-wald-and-likelihood-ratio-tests/pearson-s-chi-square-goodness-of-fit-test/mem-lp-comp-of-discrete.md): each term $\frac{N_h}{N}\bar y_{S_h}$ is a function of $S_h$, a random element of the finite set of subsets of $U_h$, so it is square integrable.
- [Variance sum eq sum Variance add](../../../moments/variances-and-covariances/centering-and-variance-of-finite-sums/variance-sum-eq-sum-variance-add.md): $\operatorname{Var}(\bar y_{st})$ is the sum of the variances of the $H$ terms and of their covariances for $h \ne k$.
- [Measurable functions of independent random variables are independent](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md): the terms are measurable functions of the independent random subsets $S_1, \dots, S_H$, so they are independent.
- [Two members of an independent family of random variables are independent](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-indep-fun.md): the terms of strata $h \ne k$ are independent.
- [Covariance correlation eq zero of indep Fun](../../../moments/variances-and-covariances/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md): so their covariance is $0$.
- [Variance of an affine image](../../item-response-and-measurement-models/item-response-models/scales-of-measurement/variance-const-mul-add-const.md): with $b = 0$, the variance of the term of stratum $h$ is $(N_h/N)^2 \operatorname{Var}(\bar y_{S_h})$.

## Sources

- Shalabh, *Sampling Theory*, Chapter 4, *Stratified Sampling*, lecture notes, Department of Mathematics and Statistics, IIT Kanpur, [PDF of 5 August 2026](https://web.archive.org/web/20261020180645/https://home.iitk.ac.in/~shalab/sampling/chapter4-sampling-stratified-sampling.pdf#page=5), p. 5 ($\operatorname{Var}(\bar y_{st}) = \sum_i w_i^2 \operatorname{Var}(\bar y_i) + \sum_{i \ne j} w_i w_j \operatorname{Cov}(\bar y_i, \bar y_j)$, where the covariances between distinct strata vanish because the strata are sampled independently).
- Penn State STAT 506, *Sampling Theory and Methods*, Lesson 6, *Part A: Stratified Sampling*, Section 6.1, *How to Use Stratified Sampling*, <https://online.stat.psu.edu/stat506/Lesson06.html> (read 15 December 2026): $\operatorname{Var}(\hat\tau_{st}) = \sum_h \operatorname{Var}(\hat\tau_h)$ for the estimated total, by the independence of the strata, with $\hat\mu_{st} = \hat\tau_{st}/N$.
