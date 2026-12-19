# The metric Cauchy criterion

For a net $u$ in a pseudometric space, indexed by a nonempty join semilattice, the net is Cauchy if and only if for each $\varepsilon>0$ there is an index $N$ such that $d(u_m,u_n)<\varepsilon$ whenever $m,n\ge N$.

For a sequence $u$ in a normed field, this Cauchy condition is equivalent to the following norm test: for each $\varepsilon>0$ there is $i$ such that $\lVert u_j-u_i\rVert<\varepsilon$ for every $j\ge i$.

## Idea

No candidate limit is needed. Two indices can be compared as soon as both are beyond the same threshold, which makes the test meaningful even in incomplete spaces.

## Statements

- [Pairwise distances on sufficiently late tails (`Metric.cauchySeq_iff`)](pairwise-distances-on-sufficiently-late-tails.md)

## In Mathlib

- [The norm test is equivalent to the metric Cauchy condition in a normed field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/CauSeqFilter.lean#L85 "isCauSeq_iff_cauchySeq")
