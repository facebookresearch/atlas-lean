# Minimum Coordinates graph

Let `L, m, q : SimplexCategory`, `τ : L ⟶ m`, `ρ : L ⟶ q`, `κ : q ⟶ L`, and
`k : Fin (q.len + 1)` satisfy `k ≤ ρ.toOrderHom (κ.toOrderHom k)`. Then
`minimumCoordinates τ ρ (κ.toOrderHom k, k) = pullbackCoordinates τ (κ.toOrderHom k, k)`,
since the minimum parameter `min (ρ(κ(k))) k` equals `k`. The graph case `κ ≫ ρ = 𝟙 q`, where
`ρ(κ(k)) = k` for every `k`, is a special case.
