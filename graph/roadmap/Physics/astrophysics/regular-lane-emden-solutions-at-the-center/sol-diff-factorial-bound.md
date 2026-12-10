# Sol diff factorial bound

Iterated Grönwall bound: two solutions with `|θ₁|, |θ₂| ≤ M` on `[0, b]` satisfy
`|θ₁ x - θ₂ x| ≤ 2 M (3 M² x² / 2)ⁿ / n!` for every `n : ℕ` and `x ∈ [0, b]`. It follows
by induction on `n` from the Volterra inequality
`|θ₁ - θ₂|(x) ≤ ∫₀ˣ 3 M² s |θ₁ - θ₂|(s) ds`.
