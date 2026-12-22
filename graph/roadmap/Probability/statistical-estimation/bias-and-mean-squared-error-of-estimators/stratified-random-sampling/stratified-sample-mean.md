# Stratified sample mean

Let $U$ be a finite population of $N$ units with values $y_i \in \mathbb{R}$, [partitioned](../../../../SetTheory/sets-functions-relations/set-partition.md) into $H \ge 1$ strata $U_1, \dots, U_H$ (nonempty, pairwise disjoint, with union $U$) of sizes $N_h = |U_h|$, and write $W_h = N_h/N$ for the weight of stratum $h$. For samples $s_1 \subseteq U_1, \dots, s_H \subseteq U_H$, one from each stratum, the *stratified sample mean* is

$$\bar y_{st}(s_1, \dots, s_H) = \sum_{h=1}^H W_h\, \bar y_{s_h} = \frac{1}{N} \sum_{h=1}^H N_h\, \bar y_{s_h},$$

where $\bar y_{s_h} = \frac{1}{|s_h|} \sum_{i \in s_h} y_i$ is the [sample mean](../../../nonparametric-survival/potential-outcomes-and-causal-identification/sample-mean.md) of $y$ over $s_h$, with $\bar y_\emptyset = 0$. At a [stratified random sample](stratified-random-sample.md) $(S_1, \dots, S_H)$ it is the random variable $\bar y_{st} = \sum_h W_h\, \bar y_{S_h}$.

## Depends on

- [Partition of a set into nonempty pairwise disjoint blocks](../../../../SetTheory/sets-functions-relations/set-partition.md)
- [Sample mean over a set of units](../../../nonparametric-survival/potential-outcomes-and-causal-identification/sample-mean.md)
- [Stratified random sample drawn without replacement](stratified-random-sample.md)

## Sources

- Shalabh, *Sampling Theory*, Chapter 4, *Stratified Sampling*, lecture notes, Department of Mathematics and Statistics, IIT Kanpur, [PDF of 5 August 2026](https://web.archive.org/web/20261020180645/https://home.iitk.ac.in/~shalab/sampling/chapter4-sampling-stratified-sampling.pdf#page=4), p. 4 (the sample mean $\bar y_i$ of the $i$th stratum, the weights $w_i = N_i/N$, and $\bar y_{st} = \frac{1}{N}\sum_{i=1}^k N_i \bar y_i$).
- Penn State STAT 506, *Sampling Theory and Methods*, Lesson 6, *Part A: Stratified Sampling*, Section 6.1, *How to Use Stratified Sampling*, <https://online.stat.psu.edu/stat506/Lesson06.html> (read 15 December 2026): the estimator $\bar y_{st} = \frac{1}{N}\sum_{h=1}^L N_h \bar y_h$ under stratified random sampling.
