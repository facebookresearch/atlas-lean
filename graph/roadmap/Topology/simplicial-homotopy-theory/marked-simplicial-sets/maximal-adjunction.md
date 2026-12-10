# Maximal Adjunction

The forgetful functor from marked simplicial sets to simplicial sets is left adjoint to the maximal-marking functor
$Y \mapsto Y^\sharp$. The bijection of hom-sets sends a map of simplicial sets $X \to Y$ to the same map, as a morphism
$(X, E) \to Y^\sharp$.

Here a marked simplicial set is a simplicial set $X$ together with a set of edges (1-simplices) of $X$, the marked edges, that contains every degenerate edge $s_0(v)$ for $v$ a vertex of $X$; a morphism of marked simplicial sets is a map of simplicial sets that sends marked edges to marked edges.

## Sources

- [`SSet.Marked.maximalAdjunction`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/SimplicialSet/Marked/Basic.lean#L132).
