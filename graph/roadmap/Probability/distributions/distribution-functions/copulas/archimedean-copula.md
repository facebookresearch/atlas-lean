# Archimedean construction from a function ψ

For any `ψ : ℝ → ℝ`,
`archimedeanCopula ψ u v = ψ^{[-1]}(ψ u + ψ v)`, with `ψ^{[-1]} = generatorPseudoInv ψ`, when
`u > 0` and `v > 0`, and `archimedeanCopula ψ u v = 0` when `u ≤ 0` or `v ≤ 0`.

## Sources

- C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*, Biometrika 110 (2023), checked against the open-access preprint arXiv:2104.06872: Section 3, equation (3.1), calls `ψ^{[-1]}(ψ(u) + ψ(v))` the Archimedean copula of `ψ` when `ψ` is a generator there, a continuous, strictly decreasing and convex function on `[0, 1]` with `ψ(1) = 0`; the formula for any `ψ` and the value `0` when `u ≤ 0` or `v ≤ 0` are original to this formalization.
