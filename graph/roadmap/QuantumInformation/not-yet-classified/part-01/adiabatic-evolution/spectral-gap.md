# Instantaneous spectral gap

For a Hermitian operator `A` with ground-state energy `E₀`
(`groundEnergy`), the gap `Δ = min(σ(A) \ {E₀}) - E₀` between `E₀` and the next eigenvalue. In
finite dimension `E₀` is isolated in the spectrum as soon as `A` has another eigenvalue, and
then `Δ > 0` (`spectralGap_pos`); without a second eigenvalue the infimum of the empty set is `0`
and the value carries no meaning.

## Sources

- J. Roland and N. J. Cerf, *Quantum search by local adiabatic evolution*, Phys. Rev. A 65 (2002), 042308 (read in arXiv:quant-ph/0107015), section "Adiabatic theorem", equations (2) and (3), for the instantaneous eigenvalues `E₀ ≤ E₁ ≤ ⋯` and the minimum gap `min (E₁ - E₀)`; S. Jansen, M.-B. Ruskai and R. Seiler, *Bounds for the adiabatic approximation with applications to quantum computation*, J. Math. Phys. 48 (2007), 102111, Section I, for the ground state of `H(s)`.
