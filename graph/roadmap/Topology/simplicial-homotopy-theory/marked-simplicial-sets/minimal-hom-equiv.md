# Minimal Hom Equiv

For a simplicial set $X$ and a marked simplicial set $(Y, E)$, taking the underlying map is a bijection from the morphisms of marked
simplicial sets $X^\flat \to (Y, E)$ to the maps of simplicial sets $X \to Y$; its inverse regards a map as a morphism out of the
minimal marking.

Here a marked simplicial set is a simplicial set $X$ together with a set of edges (1-simplices) of $X$, the marked edges, that contains every degenerate edge $s_0(v)$ for $v$ a vertex of $X$; a morphism of marked simplicial sets is a map of simplicial sets that sends marked edges to marked edges.

## Sources

- [`SSet.Marked.minimalHomEquiv`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/SimplicialSet/Marked/Basic.lean#L109).
