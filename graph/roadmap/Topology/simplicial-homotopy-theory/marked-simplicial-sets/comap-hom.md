# Comap Hom

Let $(Y, E)$ be a marked simplicial set and $f \colon X \to Y$ a map of simplicial sets. Then $f$ is a morphism of marked simplicial
sets from $X$ with the marking pulled back along $f$, in which an edge $e$ is marked exactly when $f(e) \in E$, to $(Y, E)$.

Here a marked simplicial set is a simplicial set $X$ together with a set of edges (1-simplices) of $X$, the marked edges, that contains every degenerate edge $s_0(v)$ for $v$ a vertex of $X$; a morphism of marked simplicial sets is a map of simplicial sets that sends marked edges to marked edges.

## Sources

- [`SSet.Marked.comapHom`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/SimplicialSet/Marked/Basic.lean#L147).
