# Elastic Net Objective

For a real design matrix `X` with `N` rows and finitely many features, responses `y`, and
real weights `lam, α`, the raw-scale criterion at an intercept `c` and slopes `b` is
`(1/(2N)) ∑ i, (y i − (c + (X *ᵥ b) i))² + lam * Pα(b)`, with `Pα` the elastic-net penalty.
The intercept is unpenalized. If `N = 0`, division by zero gives `1/(2N) = 0`: the loss vanishes
and only `lam * Pα(b)` remains.
