# Positivity of the Petersson pairing

For a nonzero cusp form `f` of weight `k` on `Γ₀(N)`,
`N ≥ 1`, the Petersson norm `⟨f, f⟩` (`CuspForm.petersson f f`) is a positive real number:
its imaginary part is `0` and its real part is positive.

`⟨f, f⟩` is the integral of `|f|² yᵏ ≥ 0` over the fundamental set `D` of `Γ₀(N)`
(`petersson_eq_integral_gammaFundamentalSet`). Since `f ≠ 0` is holomorphic on the connected
upper half-plane, it does not vanish identically on the open interior of `𝒟`, so `|f|² yᵏ > 0` on a
nonempty open subset of `D`, which has positive hyperbolic volume.

## Sources

- worked out here from the definitions.
