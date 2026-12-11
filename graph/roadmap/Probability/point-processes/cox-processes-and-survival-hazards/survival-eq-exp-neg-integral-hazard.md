# Survival probability from the conditional hazard

Let `S(s) = Pr(T > s)` and
`H(s) = E[r_s 𝟙{T > s}]` for an instantaneous rate `0 ≤ r_s ≤ c`, so that
`0 ≤ H(s) ≤ c S(s)`, and suppose `S(s) = 1 - ∫_0^s H` for `s ∈ [0, t]` (the integrated form of
`Pr(T ≤ s + h | T > s) = h E[r_s | T > s] + o(h)`), with `H` integrable on `[0, t]`. Then
`S(t) = exp(-∫_0^t H(u) / S(u) du)`, the exponential of minus the integrated conditional hazard
`E[r_u | T > u] = H(u) / S(u)` (`S` is automatically positive, and the quotient is read as `0`
where `S` vanishes).

## Sources

- J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28, doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1), Section 3.1, Eqs. (17)–(21).
