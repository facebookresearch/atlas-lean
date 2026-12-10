# Comap comp

Let $(Z, E)$ be a marked simplicial set and let $f \colon X \to Y$ and $g \colon Y \to Z$ be maps of simplicial sets. Pulling the
marking of $Z$ back along $g \circ f$ gives the same marked simplicial set as pulling it back first along $g$ and then along $f$:
in both, an edge $e$ of $X$ is marked exactly when $g(f(e)) \in E$.

Here a marked simplicial set is a simplicial set $X$ together with a set of edges (1-simplices) of $X$, the marked edges, that contains every degenerate edge $s_0(v)$ for $v$ a vertex of $X$; a morphism of marked simplicial sets is a map of simplicial sets that sends marked edges to marked edges.

## Sources

- [`SSet.Marked.comap_comp`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/SimplicialSet/Marked/Basic.lean#L156).
