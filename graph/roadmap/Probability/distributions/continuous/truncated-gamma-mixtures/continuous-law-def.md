# Continuous Law def

The continuous component maps the measure with unnormalized density
`Real.exp (-x) * x ^ (a - 1)` on `Ioc 0 b` by `fun x => x / b` and scales it by
`(ENNReal.ofReal (lowerGamma a b))⁻¹`.
