# Exact two-sided sign test for a median

Let $D_1,\ldots,D_n$ be independent, identically distributed real differences with a continuous distribution, $n\ge1$. Under the null that $m_0$ is a population median, the positive count $S=\#\{i:D_i>m_0\}$ has the binomial law with parameters $n$ and $1/2$. For an observed count $s$, the exact two-sided p-value using distance from $n/2$ is

$$
p_n(s)=2^{-n}\sum_{\substack{0\le j\le n\\ |2j-n|\ge |2s-n|}}\binom{n}{j}.
$$

## Why the count works

A median leaves at least half the mass on each weak side. With no atom at the median the two strict sides each have probability $1/2$. The indicators of $D_i>m_0$ are therefore independent fair Bernoulli variables. Exactly $\binom{n}{j}$ of their $2^n$ equally likely strings have $j$ positives. Summing the masses of counts at least as far from the center as the observed count includes both tails and counts a central outcome only once. No symmetry of the differences is required.

## Expansion

Statement prerequisites:

- [Median of a measure on the real line](../../../distributions/distribution-functions/median-of-a-distribution/is-median.md)
- [Binomial law as a probability measure](../../../central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md)

Proof prerequisites:

- [Median of a measure on the real line](../../../distributions/distribution-functions/median-of-a-distribution/is-median.md)
- [Binomial law as a probability measure](../../../central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md)
- [Binomial distribution of a sum of IID Bernoulli variables](../../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf-iid.md)

## Sources

- C. Geyer, [*Nonparametric Tests and Confidence Intervals*, §§1.1–1.2](https://www.stat.umn.edu/geyer/old03/5102/notes/rank.pdf), sign indicators under a continuous median null and the two-tailed binomial calculation.
- Penn State STAT 500, [Lesson 11, “The Sign Test”](https://online.stat.psu.edu/stat500/Lesson11), the sign statistic and the exact binomial reference distribution.
