# Complete separation prevents a logistic maximum-likelihood estimate

For the
single-covariate design $x = (-1, 1)$ without intercept or offset and responses $y = (0, 1)$, the
logistic log-likelihood has no maximizer. See `logisticLogLik_separation` for its closed form
$\ell(\beta) = -2\log(1 + e^{-\beta})$, and `separationDesign_mulVec_injective` with
`logisticLogLik_maximizer_unique` for why a maximizer would be unique.
