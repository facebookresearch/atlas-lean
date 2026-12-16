# Colimit Cocone ι hom

For each object $j$ of $J$, the leg at $j$ of the marked cocone built from a cocone $c$ over the underlying diagram of simplicial
sets has as its underlying map of simplicial sets the leg $c_j$ of $c$.

Here $F$ is a diagram of marked simplicial sets indexed by a category $J$, and $c$ is a cocone over the underlying diagram of simplicial sets, with apex $C$ and legs $c_j \colon F(j) \to C$. The image-generated marking of $C$ marks an edge of $C$ exactly when it is degenerate or equals $c_j(b)$ for some $j$ and some marked edge $b$ of $F(j)$.

## Sources

- [`SSet.Marked.colimitCocone_ι_hom`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/SimplicialSet/Marked/Colimits.lean#L45).
