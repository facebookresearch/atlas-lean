# Stratified random sample drawn without replacement

Let $U$ be a finite population of $N$ units, [partitioned](../../../../SetTheory/sets-functions-relations/set-partition.md) into $H \ge 1$ strata $U_1, \dots, U_H$: nonempty, pairwise disjoint subsets of $U$ whose union is $U$. Write $N_h = |U_h|$, so that $N = N_1 + \dots + N_H$, and let $n_1, \dots, n_H$ be integers with $1 \le n_h \le N_h$. A *stratified random sample* of sizes $n_1, \dots, n_H$, drawn without replacement, is a family $(S_1, \dots, S_H)$ of random subsets $S_h \subseteq U_h$ on a [probability space](../../../foundations/probability-measures/is-probability-measure.md) $(\Omega, \mathcal F, P)$, each event $\{S_h = s\}$ lying in $\mathcal F$, such that:

- for each $h$, $S_h$ is a simple random sample of $n_h$ units of $U_h$ drawn without replacement: its law is the [uniform distribution](../../../distributions/discrete/discrete-uniform-distribution/uniform-finset.md) on the $\binom{N_h}{n_h}$ subsets of $U_h$ with $n_h$ elements, so that $P(S_h = s) = \binom{N_h}{n_h}^{-1}$ for each such subset $s$;
- the random subsets $S_1, \dots, S_H$ are [independent](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md): the σ-fields $\sigma(S_h) = \{\{S_h \in A\} : A \text{ a set of subsets of } U_h\}$, $h = 1, \dots, H$, are independent.

## Depends on

- [Partition of a set into nonempty pairwise disjoint blocks](../../../../SetTheory/sets-functions-relations/set-partition.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Uniform distribution on a finite set](../../../distributions/discrete/discrete-uniform-distribution/uniform-finset.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Sources

- Shalabh, *Sampling Theory*, Chapter 4, *Stratified Sampling*, lecture notes, Department of Mathematics and Statistics, IIT Kanpur, [PDF of 5 August 2026](https://web.archive.org/web/20261020180645/https://home.iitk.ac.in/~shalab/sampling/chapter4-sampling-stratified-sampling.pdf#page=3), p. 3 (the design: disjoint strata whose sizes $N_i$ add up to $N$, and in stratum $i$ a simple random sample of $n_i$ units, the strata being sampled independently) and p. 5 (sampling without replacement within each stratum, independently across strata).
- Penn State STAT 506, *Sampling Theory and Methods*, Lesson 6, *Part A: Stratified Sampling*, Section 6.1, *How to Use Stratified Sampling*, <https://online.stat.psu.edu/stat506/Lesson06.html> (read 15 December 2026): the design, a population divided into disjoint strata with a simple random sample taken in each and the strata sampled independently.
