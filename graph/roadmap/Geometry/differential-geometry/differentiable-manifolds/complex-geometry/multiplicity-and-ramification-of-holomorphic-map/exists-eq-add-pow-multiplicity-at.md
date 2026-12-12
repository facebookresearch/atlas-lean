# Local normal form

Let `X` and `Y` be one-dimensional complex manifolds (`ChartedSpace ℂ`
with `IsManifold 𝓘(ℂ) 1`), and let `f : X → Y` be holomorphic at every point near `p` and not
constant on any neighbourhood of `p`, and let `m = multiplicityAt f p`, `φ = chartAt ℂ p`,
`ψ = chartAt ℂ (f p)`. There are an open set `s ∋ φ p` and a function `u : ℂ → ℂ`, analytic at every
point of `s` and injective on `s`, with `u (φ p) = 0` and `deriv u (φ p) ≠ 0`, such that every
`x ∈ φ.source` with `φ x ∈ s` satisfies `f x ∈ ψ.source` and `ψ (f x) = ψ (f p) + u (φ x) ^ m`: in
the coordinate `u ∘ φ` near `p` and the coordinate `ψ - ψ (f p)` near `f p`, `f` is `ζ ↦ ζ ^ m`.
