# Boundary map over `ℤ₂`

For a finite vertex type `V`, the linear map on functions
`c : Finset V → ZMod 2` with `(∂ c)(τ) = ∑_{v ∉ τ} c(τ ∪ {v})` for a nonempty `τ`, a sum over
the sets `τ ∪ {v}` having `τ` as a face with one vertex less, and with the convention
`(∂ c)(∅) = 0`, the empty set not being a simplex.

## Sources

- Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929, Methods, "Homology" (`∂_k σ^k = ∑_{i=0}^{k} σ_i^{k-1}` with `ℤ₂` coefficients).
