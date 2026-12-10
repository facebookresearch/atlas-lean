# Discrete replicator dynamics of a coordination game

**Discrete replicator dynamics of a coordination game** (Mehta, Panageas and Piliouras 2015,
equation (4) with `A = B`). For a real `M × N` matrix `B`, the map sends `z = (x, y)` to
`(x', y')` with `x'ᵢ = xᵢ (B y)ᵢ / xᵀ B y` and `y'ⱼ = yⱼ (xᵀ B)ⱼ / xᵀ B y`. It is defined for all
pairs of vectors, with Lean's `a / 0 = 0` where `xᵀ B y = 0`.
