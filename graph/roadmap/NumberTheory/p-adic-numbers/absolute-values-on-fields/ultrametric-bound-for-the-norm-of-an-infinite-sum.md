# Ultrametric bound for the norm of an infinite sum

Let $M$ be a commutative additive group with a seminorm $\|\cdot\|$ whose distance $d(x,y)=\|x-y\|$ is [ultrametric](../../../Topology/metric-spaces/is-ultrametric-dist.md), and let $(f_i)_{i\in I}$ be a family of elements of $M$. Then

$$
\Bigl\|\sum_{i\in I}f_i\Bigr\|\le\sup_{i\in I}\|f_i\|.
$$

The sum is the limit of the partial sums over the finite subsets of $I$, directed by inclusion, if there is one, and $0$ otherwise. When there are several limits, they all have the same seminorm. The supremum is taken in $\mathbb R$, and is $0$ if $I$ is empty or the numbers $\|f_i\|$ are unbounded. Completeness of $M$ is not assumed.

## Sources

- The mathlib Community, *mathlib4*, [`IsUltrametricDist.norm_tsum_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Ultra.lean#L340-L341 "IsUltrametricDist.norm_tsum_le"), the additive form of `IsUltrametricDist.norm_tprod_le`.
