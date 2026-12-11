# Atoms subset of mem rreach

When `(T.atoms x₀).card ≤ K` and every successor of every state has at most $K$ supporting
pairs, every state `y ∈ Reach T.rsucc x₀` satisfies `T.atoms y ⊆ B₀ ×ˢ B₀` and
`(T.atoms y).card ≤ K` for
`B₀ := (T.atoms x₀).image Prod.fst ∪ (T.atoms x₀).image Prod.snd ∪ Finset.range (K + 1)`.
