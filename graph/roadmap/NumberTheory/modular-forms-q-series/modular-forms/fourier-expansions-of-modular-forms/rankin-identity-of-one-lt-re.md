# Ogg's identity for Rankin's `L`-function, on `Γ₁(N)`

Let `N ≥ 1`, let `f = ∑ aₙ qⁿ` and
`g = ∑ bₙ qⁿ` be cusp forms of weight `k ≥ 0` on `Γ₁(N)` with `f ḡ yᵏ` invariant under `Γ₀(N)`
(`RankinInvariant`), let `ζ_N(s) = ∑_{(n, N) = 1} n^{-s}` (the `L`-series of
the principal character modulo `N`), let `P = ∫_D f ḡ yᵏ dμ` over the fundamental set `D` of
`Γ₀(N)` (`rankinPetersson`), and let `I⁰_d(s) = ∫_D f ḡ yᵏ Λ₀(Nz/d, s) dμ`
(`rankinEpsteinIntegral`), with `Λ₀` the entire part of the completed Epstein zeta function. For
`Re s > 1`,

$$\left(\frac{2\pi}{\sqrt N}\right)^{-2s} \Gamma(s)\, \Gamma(s + k - 1)\, \zeta_N(2s)
  \sum_{n \ge 1} a_n \overline{b_n}\, n^{-(s + k - 1)} = \frac{(4\pi)^{k-1}}{2} \sum_{d \mid N}
  \mu(d)\, d^{-s} \left( I^0_d(s) - \frac{P}{s} - \frac{P}{1 - s} \right).$$

The bracket is `∫_D f ḡ yᵏ Λ(Nz/d, s) dμ` (`integral_mul_completedEpsteinZeta'`), since
`Λ = Λ₀ - 1/s - 1/(1 - s)`.

Rankin's unfolding identity (`rankin_unfolding_identity`) gives `∫_D f ḡ yᵏ E_N(z, s)` as
`(4π)^{-(s+k-1)} Γ(s + k - 1) ∑ aₙ b̄ₙ n^{-(s+k-1)}`; multiplying by `2π^{-s} Γ(s) ζ_N(2s)` and
substituting `2π^{-s} Γ(s) ζ_N(2s) E_N(z, s) = N^{-s} ∑_{d ∣ N} μ(d) d^{-s} Λ(Nz/d, s)`
(`two_mul_cpow_mul_Gamma_mul_eisensteinSeriesGamma0Cont`) gives the identity, with
`(2π/√N)^{-2s} (4π)^s π^s N^{-s} = 1` (`cpow_rankin_factor`).

## Sources

- worked out from the unfolding identity and the Eisenstein continuation.
