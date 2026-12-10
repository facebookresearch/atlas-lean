# Horizontal Band Draft

Draft for a rational target volume `q`: write `Cᵢ` for the cumulative volume at height
`hᵢ` and `aᵢ` for band `i`'s area. Return `none` if `q < 0` or `q > Cₙ`. Otherwise choose
the least `i < n` with `q ≤ Cᵢ₊₁`; return `none` if there is no such band, and
`some (hᵢ + (q - Cᵢ) / aᵢ)` if there is one, using rational division
(division by zero gives zero). `none` is distinct from the rational height `some 0`.
