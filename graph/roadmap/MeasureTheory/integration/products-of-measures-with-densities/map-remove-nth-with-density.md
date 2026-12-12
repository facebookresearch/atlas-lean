# Marginal of a measure with density on a finite product

Let `μ i` be σ-finite measures on
measurable spaces `α i`, for `i : Fin (n + 1)`, let `ρ` be a measurable function from
`∀ i, α i` to `[0, ∞]` and let `k : Fin (n + 1)`. The image, under deleting the `k`-th
coordinate, of the measure with density `ρ` with respect to the product measure `∏ i, μ i` is
the measure with density `y ↦ ∫⁻ t, ρ (Fin.insertNth k t y) ∂μ k` with respect to the product
of the other factors `∏ j, μ (k.succAbove j)`.
