# Minimal

The minimal-marking functor from simplicial sets to marked simplicial sets: it sends a simplicial set $X$ to $X^\flat$, in which
exactly the degenerate edges are marked, and a map of simplicial sets $f \colon X \to Y$ to $f$ itself, as a morphism
$X^\flat \to Y^\flat$.

Here a marked simplicial set is a simplicial set $X$ together with a set of edges (1-simplices) of $X$, the marked edges, that contains every degenerate edge $s_0(v)$ for $v$ a vertex of $X$; a morphism of marked simplicial sets is a map of simplicial sets that sends marked edges to marked edges.

## Sources

- [`SSet.Marked.minimal`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/SimplicialSet/Marked/Basic.lean#L95).
