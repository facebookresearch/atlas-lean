# Closed-form selling quantile of `diminishCurve` on `(v, U)`

Under the hypotheses of
`oddsData_diminish` together with `sellQuantile r v < 1`, for every `p ∈ [v, U)`, `sellQuantile
(diminishCurve r D U) p = 1 - Fp'`, where `Fp' = p * F / (p * exp (-D) + (p - 1) * F * (1 - exp
(-D)))` at `F = 1 - sellQuantile r p`.
