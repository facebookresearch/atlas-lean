# Short exact sequences of discrete topological representations

Let `G` be a topological group and let `0 → X₁ → X₂ → X₃ → 0` be a short complex of
topological representations of `G` whose three terms carry the discrete topology. Suppose that
`X₁ → X₂` is injective, that every element
of `X₂` sent to `0` in `X₃` lies in the image of `X₁`, that `X₂ → X₃` is surjective, and that for
every `y` in `X₂` the set `{x : G | X₂.ρ x y = y}` of elements of `G` fixing `y` is open. Then the
complex satisfies `TopRep.ContShortExact`. No compactness of `G` is assumed; short exact sequences
of discrete modules with a continuous action of a profinite group are a special case, among them
the Kummer sequence `0 → A[m] → A → A → 0` of such a module `A` on which multiplication by `m` is
surjective.
