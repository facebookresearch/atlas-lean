# Solves Inverse Tail

The classical finite-horizon initial-value condition on `F`. Write `λ = birth` and
`g = deathKernel μ`. It requires `F(0) = 1` and, for every `0 ≤ t ≤ T`,

`F′(t) = λ(T−t) · (F(t) − ∫₀ᵗ F(s) g(T−t,T−s) ds)`.

The derivative is taken within `[0,T]`, hence from one side at either endpoint when `T > 0`.
In `g(T−t,T−s)` the first argument is a birth time and the second a possible death time.
The predicate does not assert existence or uniqueness.

## Sources

- A. Lambert, *The genealogy of a sample from a binary branching process*, arXiv:1710.02220v1, pp. 5–6, Theorem 1 and equations (2)–(4) (finite-horizon differential equation).
