# Intrinsic doubling with an open-ball cover bound

Let $(X,d)$ be a metric space, $K\subseteq X$ and $L$ a nonnegative integer. Write $B_K(x,r)=\{y\in K:d(x,y)<r\}$. The set $K$ is *intrinsically $L$-doubling* if for every $x\in K$ and every real $r>0$ there is a finite set $F\subseteq K$ with $|F|\le L$ and

$$
B_K(x,r)\subseteq\bigcup_{c\in F} B_K(c,r/2).
$$

This convention allows $K=\varnothing$ and requires the centers to belong to $K$.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Sources

- [`CompactModel.lean`, `DoublingAtMost`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/CompactModel.lean#L8-L11).
- [`IntrinsicCovers.lean`, `AmbientDoubling` and `doubling_iff_ambient`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/IntrinsicCovers.lean#L11-L38).
