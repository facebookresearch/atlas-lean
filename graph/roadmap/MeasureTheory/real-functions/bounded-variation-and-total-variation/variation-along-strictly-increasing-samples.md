# Variation along strictly increasing samples

Let $S$ be a subset of a linearly ordered set $A$ and let $f:A\to E$. Suppose $E$ is a topological space with an extended pseudometric $d$ taking values in $[0,\infty]$. Assume that every open set of $E$ is open for $d$ and that the two topologies agree on each set $\{y\in E:d(x,y)<\infty\}$ for $x\in E$.

The [variation of $f$ on $S$](bounded-variation-on.md), defined using nondecreasing samples, is unchanged if the sample points must be strictly increasing:

$$
\operatorname{Var}_S(f)=
\sup_{\substack{m\ge 0,\ t_0<\cdots<t_m\\ t_0,\ldots,t_m\in S}}
\sum_{i=0}^{m-1} d\bigl(f(t_{i+1}),f(t_i)\bigr).
$$

Here $m$ is an integer. The values of $f$ at different sample points may coincide. A one-point sample contributes zero, and for $S=\varnothing$ the supremum is zero in $[0,\infty]$.

Source: Mathlib, [`eVariationOn.eVariationOn_eq_strictMonoOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/EMetricSpace/BoundedVariation.lean#L125-L128 "eVariationOn.eVariationOn_eq_strictMonoOn").
