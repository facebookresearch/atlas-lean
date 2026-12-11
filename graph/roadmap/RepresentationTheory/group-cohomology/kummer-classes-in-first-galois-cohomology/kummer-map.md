# Kummer Map

The Kummer map of a discrete divisible topological representation `M` of a locally compact
group `G` over `ℤ`, for `m ∈ 𝓜`: the map from the invariants `(TopRep.invariantsFunctor ℤ G).obj M`
of `M` to the underlying `ℤ`-module of `continuousCohomology 1 (M.torsionBy m)` that sends an
invariant element to the image, under the connecting map
`ContinuousCohomology.δ (M.kummerShortComplex_contShortExact hm) 0 1 rfl` of the Kummer sequence
`0 → M[m] → M → M → 0`, of its inverse image under `ContinuousCohomology.zeroIso M`.
