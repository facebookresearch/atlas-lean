# Archimedean pseudo-inverse

For any `ψ : ℝ → ℝ`, read on `(0, 1]`,
`generatorPseudoInv ψ s` is the supremum of `{t ∈ (0, 1] | s ≤ ψ t}`, with the convention that the
supremum of the empty set is `0` (`Real.sSup_empty`).

## Sources

- C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*, Biometrika 110 (2023), checked against the open-access preprint arXiv:2104.06872: Section 3, after equation (3.1), defines the pseudo-inverse `ψ^{[-1]}` of a generator `ψ`; the supremum formula, for any `ψ`, is original to this formalization.
