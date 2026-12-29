# Domain Coordinates graph

Let `L, m, q : SimplexCategory`, `τ : L ⟶ m`, `ρ : L ⟶ q`, `κ : q ⟶ L`, and
`k : Fin (q.len + 1)` satisfy `ρ.toOrderHom (κ.toOrderHom k) = k`. Then
`domainCoordinates τ ρ (κ.toOrderHom k, k) = pullbackCoordinates τ (κ.toOrderHom k, k)`,
since the two parameter coordinates agree. The graph case `κ ≫ ρ = 𝟙 q`, where `ρ(κ(k)) = k` for
every `k`, is a special case.
