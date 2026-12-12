# Neg Binomial Measure

The negative binomial law with size `θ` and mean `μ` as a measure on `ℕ`: the count `k` has
mass `NB(k; θ, μ) = θ⁽ᵏ⁾ / k! · (θ / (θ + μ)) ^ θ · (μ / (θ + μ)) ^ k` (`negBinomialReal`). The
parameter domain is `θ > 0`, `μ ≥ 0`, where it is a probability measure with mean `μ`
(`isProbabilityMeasure_negBinomialMeasure`, `integral_negBinomialMeasure`); outside it a negative
value of the formula is read as mass `0`.
