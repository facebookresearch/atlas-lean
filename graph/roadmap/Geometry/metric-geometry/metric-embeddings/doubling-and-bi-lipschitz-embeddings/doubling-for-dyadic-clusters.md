# Compactness and doubling for dyadic clusters

Let $B$ be a real normed space, $v\in B$ a unit vector and $L$ a nonnegative integer. For $j=0,1,\ldots$ put $r_j=2^{-(j+1)}$. Let $C_j\subseteq B$ be finite, possibly empty, and intrinsically $L$-doubling. Suppose that for every such $j$,

$$
\|z-r_j v\|\le r_j/100\qquad(z\in C_j).
$$

Then $K=\{0\}\cup\bigcup_{j\ge 0} C_j$ is compact and intrinsically $(1+5L^2)$-doubling. The cover bound applies to every open ball in $K$, including balls meeting several clusters. Completeness of $B$ is not assumed.

## Depends on

- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Intrinsic doubling with an open-ball cover bound](intrinsic-open-ball-doubling.md)

## Proof depends on

- [Compactness of shrinking finite sets together with their limit point](compactness-of-shrinking-finite-sets.md)
- [Iteration of intrinsic open-ball covers](iteration-of-intrinsic-covers.md)

## Sources

- [`ClusterScales.lean`, `clusterScale`, `cluster_separation` and `five_scales`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/ClusterScales.lean#L12-L94).
- [`ClusterCover.lean`, `ambient_doubling_clusters` and `compact_doubling_clusters`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/ClusterCover.lean#L15-L131).
- [Verification configuration for the compact embedding obstruction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CompactBanach.json#L1-L14).
