# Pairwise distances on sufficiently late tails

For a net $u$ in a pseudometric space, indexed by a nonempty join semilattice, the net is Cauchy if and only if for each $\varepsilon>0$ there is an index $N$ such that $d(u_m,u_n)<\varepsilon$ whenever $m,n\ge N$.

For a sequence $u$ in a normed field, this Cauchy condition is equivalent to the following norm test: for each $\varepsilon>0$ there is $i$ such that $\lVert u_j-u_i\rVert<\varepsilon$ for every $j\ge i$.

## Sources

Source: Mathlib, [`Metric.cauchySeq_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Cauchy.lean#L59 "Metric.cauchySeq_iff").

Source for the normed-field equivalence: Mathlib, [`isCauSeq_iff_cauchySeq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/CauSeqFilter.lean#L85 "isCauSeq_iff_cauchySeq").
