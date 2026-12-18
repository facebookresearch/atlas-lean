# Hazard representation of the first point of a Cox construction

For `t ≥ 0`,
`Pr(T > t) = exp(-∫_0^t E[r(Y, u) 𝟙{T > u}] / Pr(T > u) du)`: the survival probability is the
exponential of minus the integrated conditional hazard `E[r(Y, u) | T > u]`. Unlike the Cox
formula `Pr(T > t) = E[exp(-∫_0^t r(Y, u) du)]`, the expectation here is conditioned on survival
and sits inside the exponential.

## Sources

- J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28, doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1), Section 3.1, Eq. (20), and Remark 1.
