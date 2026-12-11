# Of Min

Let $X$ be a simplicial set and $(Y, E)$ a marked simplicial set. Every map of simplicial sets $f \colon X \to Y$ is a morphism of
marked simplicial sets $X^\flat \to (Y, E)$ from the minimal marking of $X$: it sends each degenerate edge $s_0(v)$ to the degenerate
edge $s_0(f(v))$, which is marked.

Here a marked simplicial set is a simplicial set $X$ together with a set of edges (1-simplices) of $X$, the marked edges, that contains every degenerate edge $s_0(v)$ for $v$ a vertex of $X$; a morphism of marked simplicial sets is a map of simplicial sets that sends marked edges to marked edges.

## Sources

- [`SSet.Marked.ofMin`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/SimplicialSet/Marked/Basic.lean#L83).
