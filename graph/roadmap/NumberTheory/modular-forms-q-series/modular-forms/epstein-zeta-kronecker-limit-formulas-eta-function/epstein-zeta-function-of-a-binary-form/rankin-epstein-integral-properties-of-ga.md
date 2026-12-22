# The Rankin–Epstein integrals

Let `N ≥ 1`, let `f, g` be cusp forms of weight `k` on
`Γ₁(N)` with `|f ḡ yᵏ|` invariant under `Γ₀(N)` (as for cusp forms on `Γ₀(N)`,
`rankinEpsteinIntegral_properties`; forms of type `(k, ε)` with a common Dirichlet character `ε`
of `f` and `g` are another example, not treated here), let `d ∣ N`, let `Λ₀(w, s)`
(`binaryThetaΛ₀`) be the entire part `Λ(w, s) + 1/s - 1/(s - 1)` of the completed Epstein zeta
function of `Q_w(m, n) = |m + nw|²/Im w`, let `D` be the fundamental set of `Γ₀(N)`
(`gammaFundamentalSet`), and let `dμ = dx dy / y²` be the hyperbolic area measure. Then

$$I_d(s) = \int_D f(z)\, \overline{g(z)}\, (\operatorname{Im} z)^k\, \Lambda_0(Nz/d, s)
  \, d\mu(z)$$

converges absolutely for every `s ∈ ℂ`, `I_d` is an entire function of `s`, and `I_d` is bounded
on every vertical strip `σ₀ ≤ Re s ≤ σ₁`.

The integrand (`rankinEpsteinIntegrand`) is continuous in `z` (`continuousOn_binaryThetaΛ₀`) and
bounded on the upper half-plane uniformly for `s` in a strip
(`exists_norm_mul_binaryThetaΛ₀_le_of_gamma1`), and `D` has finite volume
(`CuspForm.volume_gammaFundamentalSet_ne_top`); this gives integrability and the strip bound.
For holomorphy, `s ↦ Λ₀(w, s)` is entire (`WeakFEPair.differentiable_Λ₀`); by Cauchy's estimate
on circles of radius `1`, the `s`-derivative of the integrand is bounded by the bound on a strip
of width `4`, and differentiation under the integral sign
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`) applies.

## Sources

- worked out from the bounds above.
