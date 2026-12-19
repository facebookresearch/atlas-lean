# The metric Cauchy criterion

Let $(X,d)$ be a pseudometric space, let $I$ be a nonempty partially ordered index set in which every pair has a least upper bound, and let $u:I\to X$ be a net. Then the net is Cauchy if and only if for each $\varepsilon>0$ there is an index $N$ such that $d(u_m,u_n)<\varepsilon$ whenever $m,n\ge N$.

## Idea

No candidate limit is needed. Two indices can be compared as soon as both are beyond the same threshold, which makes the test meaningful even in incomplete spaces.

## Statements

- [Pairwise distances on sufficiently late tails (`Metric.cauchySeq_iff`)](pairwise-distances-on-sufficiently-late-tails.md)

## In Mathlib

- [The norm test is equivalent to the metric Cauchy condition in a normed field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/CauSeqFilter.lean#L85 "isCauSeq_iff_cauchySeq")
