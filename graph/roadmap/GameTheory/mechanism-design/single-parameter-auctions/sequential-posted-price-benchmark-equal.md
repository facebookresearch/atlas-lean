# Sequential posted-price benchmark with an independent equal-revenue buyer

Let `μ₀` be a
shifted equal-revenue law of scale `c`, let each `ν i` be a finite-parameter triangular or
point-mass law with top value `v i` and top-atom probability `q i`, and let `σ` be an order of these
buyers with `v ∘ σ` nonincreasing. Then `sequentialPostedPriceBenchmark (Fin.cons μ₀ ν)` equals
`ENNReal.ofReal (c + sequentialPostedPriceRevenue ν σ v)`.
