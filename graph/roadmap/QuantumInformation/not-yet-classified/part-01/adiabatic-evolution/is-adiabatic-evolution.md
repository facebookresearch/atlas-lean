# Rescaled Schrödinger adiabatic evolution

For a path `H` of operators and a run time
`T > 0`, the function `ψ : ℝ → E` is the rescaled Schrödinger adiabatic evolution `ψ_T` when on
`[0, 1]` it solves `i ψ'(s) = T H(s) ψ(s)`, that is `ψ'(s) = -i T H(s) ψ(s)` (derivatives within
`[0, 1]`), and its initial vector `ψ(0)` is a unit vector in the ground space of `H(0)`, the range
of the ground-state projector `P₀(0)`. When `H` is continuous on `[0, 1]`, the solution with a given
initial vector is unique on `[0, 1]` (`IsAdiabaticEvolution.eqOn`).

## Sources

- S. Jansen, M.-B. Ruskai and R. Seiler, *Bounds for the adiabatic approximation with applications to quantum computation*, J. Math. Phys. 48 (2007), 102111, Sections I and II.
