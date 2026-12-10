# The connecting map of continuous cohomology of a discrete group is that of group cohomology

**The connecting map of continuous cohomology of a discrete group is that of group
cohomology.** Let `G` be a group with the discrete topology and `0 → X₁ → X₂ → X₃ → 0` a short
complex of topological representations of `G` over a commutative ring `k` with a topology,
satisfying `TopRep.ContShortExact`. Then under the isomorphisms `discreteIso` of continuous
cohomology with group cohomology, the connecting map `δ : Hⁱ_cts(G, X₃) → Hʲ_cts(G, X₁)`,
`j = i + 1`, is the connecting map `groupCohomology.δ` of the underlying short exact sequence of
representations (`TopRep.ContShortExact.shortExact_map_toRepFunctor`). The local compactness of
`G` that `δ` asks for holds for every discrete group, by Mathlib's instance
`AlexandrovDiscrete.toLocallyCompactSpace`.
