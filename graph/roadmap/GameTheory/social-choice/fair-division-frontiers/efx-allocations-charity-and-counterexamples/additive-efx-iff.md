# Additive efx iff

For additive real-valued valuations `v : ι → γ → ℝ` and a total allocation `A : γ → ι`,
`IsEFX v A` holds exactly when, for all agents `i` and `j` and every good `g ∈ bundle A j`,
`bundleValue v i ((bundle A j).erase g) ≤ bundleValue v i (bundle A i)`.
