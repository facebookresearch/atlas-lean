# SL₂(ℤ)-invariance of the Epstein zeta function

For `γ ∈ SL₂(ℤ)`, `w` in the upper
half-plane and every `s ∈ ℂ`, the meromorphic continuation `Z(w, s)` of the Epstein series of
`Q_w(m, n) = |m + nw|² / Im w` and its completion `Λ(w, s)` satisfy
`Λ(γ w, s) = Λ(w, s)` and `Z(γ w, s) = Z(w, s)`. Here `Λ` and `Z` are `completedEpsteinZeta'` and
`epsteinZeta'`, the functions `completedEpsteinZeta` and `epsteinZeta` extended by `0` off the
upper half-plane.

`Q_{γ w}(m, n) = Q_w(latticeMap γ (m, n))` (`normSq_div_im_smul`), where
`latticeMap γ (m, n) = (md + nb, mc + na)` for `γ = [[a, b], [c, d]]`. As `latticeMap γ` permutes
`ℤ²`, the theta functions `Θ_{γ w}` and `Θ_w` coincide; `Λ` and `Z` are built from the theta
function alone (`binaryThetaFEPair`), so they coincide too. On `Re s > 1` this is the reindexing of
the Epstein series (`epsteinSeries_smul`); here it holds for all `s` without analytic continuation.
The proof here is worked out from the theta function.
