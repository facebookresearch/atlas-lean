# Subspace Chain Iso Subcomplex naturality inclusion

Naturality of the primary subspace-chain isomorphism with respect to
subset inclusion.

For `S ⊆ T`, the square formed by the singular-chain map of
`subspaceInclOfSubset`, the two subspace isomorphisms `subspaceChainIsoSubcomplex`,
and the primary refinement `smallChainMapOfLE` commutes.

The proof is purely categorical: both composites agree after post-composing
with the mono `smallChainInclusion T`, using the inclusion triangle
`subspaceChainIsoSubcomplex_hom_comp_smallChainInclusion`,
the refinement identity `smallChainMapOfLE_comp_inclusion`,
functoriality of singular chains, and the TopCat equality
`subspaceInclOfSubset_comp`.
