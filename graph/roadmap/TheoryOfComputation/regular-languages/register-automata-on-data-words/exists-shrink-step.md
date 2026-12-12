# Successor-and-shrink step

Suppose `Q₁` and `Q₂` are finite, register `0` is defined along
all nonempty words in `A` and `B`, `K₀ ≤ r`, and every nonempty word has a nonempty word of joint
reachable size at most `K₀` whose reachable sets in `A` and `B` it contains. Given
`v : Fin d → Atom`,
`ρ : Fin d ↪ Fin r`, sets `DA₀` and `DB₀` whose configurations have register `0` empty or equal to
some `v j` and that contain `A.reachable u` and `B.reachable u`, and an input letter `p`, there
exist `d' ≤ r`, `v' : Fin d' → Atom`, `ρ' : Fin d' ↪ Fin r`, labels `P'`, and an optional store
register `st` such that `(v', P')` is valid for `A` and `B`, its two labeled certificates lie in
`A.post DA₀ p` and `B.post DB₀ p`, and updating registers storing `π • v` along `ρ` at `st` with
`a = πt • p.2` (where `πt` agrees with `π` on `v`) stores `πt • v'` along `ρ'`.
