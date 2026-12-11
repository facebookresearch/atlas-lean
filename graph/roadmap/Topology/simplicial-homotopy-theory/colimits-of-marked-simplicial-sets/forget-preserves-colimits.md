# Forget Preserves Colimits

The forgetful functor from marked simplicial sets to simplicial sets preserves colimits of all diagrams, whatever the universe
sizes of the indexing category's objects and morphisms, because it is left adjoint to the maximal-marking functor
$Y \mapsto Y^\sharp$.

Here a marked simplicial set is a simplicial set $X$ together with a set of edges (1-simplices) of $X$, the marked edges, that contains every degenerate edge $s_0(v)$ for $v$ a vertex of $X$; a morphism of marked simplicial sets is a map of simplicial sets that sends marked edges to marked edges.

## Sources

- [`SSet.Marked.forgetPreservesColimits`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/SimplicialSet/Marked/Colimits.lean#L75).
