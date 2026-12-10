# Sklar's theorem for continuous margins

Let `μ` be a probability measure on `ℝ × ℝ`, the
joint law of a pair `(T, C)`, whose marginal distribution functions `F_T = cdf μ.fst` and
`F_C = cdf μ.snd` are continuous. Then there is a copula `𝒞` (`IsCopula`) with
`P(T ≤ t, C ≤ c) = 𝒞(F_T(t), F_C(c))` for all real `t, c`, and it is unique on `[0, 1]²`: every
copula `𝒞'` with the same property agrees with `𝒞` at every point of `[0, 1]²`.

## Sources

- C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*, Biometrika 110 (2023), checked against the open-access preprint arXiv:2104.06872: Section 2, equation (2.2) and the sentence before it, where it is attributed to Sklar (1959).
