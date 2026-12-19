# Compactness of shrinking finite sets together with their limit point

In a metric space $(X,d)$ fix $o\in X$ and a sequence $(C_j)_{j\ge 0}$ of finite subsets of $X$, possibly empty. Suppose that for every real $\varepsilon>0$ there is an integer $N\ge 0$ such that $d(z,o)<\varepsilon$ whenever $j\ge N$ and $z\in C_j$. Then

$$
\{o\}\cup\bigcup_{j\ge 0} C_j
$$

is compact. The space $X$ need not be complete.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md)

## Sources

- [`CompactUnion.lean`, `compact_shrinking_union`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/CompactUnion.lean#L10-L39).
- [Verification configuration for the compact embedding obstruction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CompactBanach.json#L1-L14).
