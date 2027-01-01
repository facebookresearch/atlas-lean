# Ultrametric bound for finite sums

Let $G$ be a seminormed abelian group written additively. Suppose its pseudodistance
$d(x,y)=\|x-y\|$ is [ultrametric](../../../Topology/metric-spaces/is-ultrametric-dist.md).
Let $I$ be a set, $S\subseteq I$ a finite subset, $f:I\to G$ a function and
$C\ge 0$ a real number. If $\|f(i)\|\le C$ for every $i\in S$, then

$$
\left\|\sum_{i\in S} f(i)\right\|\le C.
$$

The set $S$ may be empty, in which case the sum is zero.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg`, the additive form of `IsUltrametricDist.norm_prod_le_of_forall_le_of_nonneg` in `Mathlib/Analysis/Normed/Group/Ultra.lean`, lines 217 and 286–291.
