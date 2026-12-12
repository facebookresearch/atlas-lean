# Curry uncurry

For marked simplicial sets $A, X, Y$, let $\underline{\mathrm{Hom}}(X, Y)$ be the marked internal Hom and give $A \times X$ the product marking (edges marked in both factors). For a marked map $g : A \to \underline{\mathrm{Hom}}(X, Y)$, uncurrying $g$ to $(g \times \mathrm{id}_X) \gg \mathrm{ev} : A \times X \to Y$ and currying back returns $g$.

## Sources

- [`SSet.Marked.curry_uncurry`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/SimplicialSet/Marked/InternalHomAdjunction.lean#L99).
