# The population mean is the weighted mean of the stratum means

Let $U$ be a finite population of $N$ units with values $y_i \in \mathbb{R}$, [partitioned](../../../../SetTheory/sets-functions-relations/set-partition.md) into $H \ge 1$ strata $U_1, \dots, U_H$ (nonempty, pairwise disjoint, with union $U$) of sizes $N_h = |U_h|$, so that $N = N_1 + \dots + N_H \ge 1$. Write $\bar Y = \frac{1}{N} \sum_{i \in U} y_i$ for the [population mean](../../../nonparametric-survival/potential-outcomes-and-causal-identification/pop-mean.md) and $\bar Y_h = \frac{1}{N_h} \sum_{i \in U_h} y_i$ for the population mean of stratum $h$. Then

$$\bar Y = \frac{1}{N} \sum_{h=1}^H N_h \bar Y_h = \sum_{h=1}^H \frac{N_h}{N}\, \bar Y_h .$$

## Depends on

- [Partition of a set into nonempty pairwise disjoint blocks](../../../../SetTheory/sets-functions-relations/set-partition.md)
- [Mean of a finite population](../../../nonparametric-survival/potential-outcomes-and-causal-identification/pop-mean.md)

## Proof depends on

- [Sum over a union of pairwise disjoint finite sets](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-bi-union.md): regrouping the sum of $y$ over $U$ by strata.

## Sources

- Shalabh, *Sampling Theory*, Chapter 4, *Stratified Sampling*, lecture notes, Department of Mathematics and Statistics, IIT Kanpur, [PDF of 5 August 2026](https://web.archive.org/web/20261020180645/https://home.iitk.ac.in/~shalab/sampling/chapter4-sampling-stratified-sampling.pdf#page=4), p. 4 (the population mean $\bar Y = \frac{1}{N}\sum_{i=1}^k N_i \bar Y_i = \sum_{i=1}^k w_i \bar Y_i$ with $w_i = N_i/N$).
- C. L. Williams, *MthSc 406: Sampling Theory and Methods*, chapter 6, *Stratified sampling*, lecture slides, Clemson University, PDF of 10 March 2008, <http://cecas.clemson.edu/~calvinw/MthSc406/pdf/MthSc406IntroChapter6.pdf>, slide 10 (the last step of $E(\bar x_{str})$: $\sum_{h=1}^L N_h \bar X_h / N = \bar X$, the population mean).
