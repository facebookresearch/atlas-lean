# Sample Tree Prob

The **sample tree probability**: for a population history `𝒩` (the set of labels alive at
each time) and a sample drawn uniformly without replacement from the individuals alive at time
`T`, the proportion of the injective samples `x : Fin m ↪ 𝒩 T` whose ancestral partition at each
time `t k` is `γ k`. It is the probability of that event under the uniform law on the injective
samples (`sampleTreeProb_eq_toOuterMeasure`), and `0` when fewer than `m` individuals are alive
at time `T` (`sampleTreeProb_of_lt`).
