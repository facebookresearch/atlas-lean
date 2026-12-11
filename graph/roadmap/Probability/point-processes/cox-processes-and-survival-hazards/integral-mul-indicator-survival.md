# Cox survival, weighted by a function of the path

For every bounded measurable `f` on the
path space and `t ≥ 0`, `E[f(Y) 𝟙{T > t}] = E[f(Y) exp(-m_Y(t))]`, where
`m_Y(t) = ∫_0^t r(Y, u) du`: given the path, the first point exceeds `t` with probability
`exp(-m_Y(t))`.

## Sources

- D. R. Cox, "Some statistical methods connected with series of events", Journal of the Royal Statistical Society, Series B 17 (1955), 129–157, doi:10.1111/j.2517-6161.1955.tb00188.x; J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28, doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1), Section 3.2, Eq. (23).
