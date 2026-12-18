# Has Pointwise Generator

The **pointwise generator** of Feller's branching diffusion with diffusion coefficient `b`
and growth rate `r`: `HasPointwiseGenerator b r f g` states that for every `x ≥ 0` the map
`t ↦ P_t f(x) = ∫ f dκ_t(x)` is differentiable at `t = 0` from the right (`t ≥ 0`) with
derivative `g x`, so that the generator `A` gives `A f = g` pointwise. For a bounded measurable
`f`, `P_t f` is the semigroup of the diffusion; for other `f` the integral takes Lean's value `0`
where `f` is not integrable. The class `𝓔_A` of Lambert and Schertzer (2020, §2.5) is that of
the continuous `f : [0, ∞) → [0, 1]` for which such a `g` exists and is continuous and bounded
on `(0, ∞)`.
