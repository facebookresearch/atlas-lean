# Solves Integrated Tail

For `λ = birth` and `g = deathKernel μ`, put
`R(u) = λ(T−u) · (F(u) − ∫₀ᵘ F(s) g(T−u,T−s) ds)`. This predicate requires all three:
`F` is continuous on `[0,T]`, `R` is interval-integrable from `0` to `T`, and
`F(t) = 1 + ∫₀ᵗ R(u) du` for each `0 ≤ t ≤ T`. In particular the initial value is one
when `T ≥ 0`. No pointwise derivative, or equation outside the horizon, is required.

## Sources

- A. Lambert, *The genealogy of a sample from a binary branching process*, arXiv:1710.02220v1, p. 6, Theorem 1, equations (3)–(4) (differential equation and constant rates; integrated here).
