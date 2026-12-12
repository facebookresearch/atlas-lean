# Cohomology Model

The finite-tuple homogeneous cochain model, with comparisons preserving its maps. For a
profinite group `G` and a discrete continuous integer `G`-module `A`, its cochains of degree `n`
are the continuous functions `x : Gⁿ⁺¹ → A` that are equivariant,
`x (g t₀, …, g tₙ) = g • x (t₀, …, tₙ)`, that is, the invariants of the action
`(g • x) (t₀, …, tₙ) = g • x (g⁻¹ t₀, …, g⁻¹ tₙ)`. Its differential is the alternating sum of the
coordinate deletions, `(d x) (t₀, …, tₙ₊₁) = ∑ᵢ (-1)ⁱ x (t₀, …, tᵢ₋₁, tᵢ₊₁, …, tₙ₊₁)`, and squares
to zero; its cohomology is the cocycles modulo the coboundaries, with zero coboundaries in degree
zero. Currying identifies the continuous functions on `Gⁿ⁺¹` with Mathlib's iterated continuous
functions, compatibly with the action, and so identifies this complex, its cocycles and its
cohomology with Mathlib's homogeneous cochains, their cocycles and `continuousCohomology`; in
degree zero, Mathlib's isomorphism with the invariants of `A` takes the class of a cocycle `x` to
`x (1)`. Evaluation on the successive prefix products `(1, t₁, t₁ t₂, …, t₁ ⋯ tₙ)` identifies the
cochains of degree `n` with the continuous functions `Gⁿ → A`, the inhomogeneous cochains.
