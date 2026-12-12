# Partial derivatives of `archimedeanCopula ψ`

Let `ψ : ℝ → ℝ` be continuous and strictly
decreasing on `(0, 1]` with `ψ(1) = 0`, let `ψ(0) = lim_{t → 0⁺} ψ(t)`, finite or `+∞`, and write
`C = archimedeanCopula ψ`. Let `u, v ∈ (0, 1]` satisfy `ψ(u) + ψ(v) < ψ(0)`, that is
`ψ(u) + ψ(v) < ψ(w)` for some `w ∈ (0, 1]`. Derivatives are taken within `[0, 1]`: one-sided at the
point `1`, ordinary at points of `(0, 1)`. If `ψ` is differentiable within `[0, 1]` at `u` and at
`C(u, v)`, with derivative `ψ'(C(u, v)) ≠ 0` there, then `u' ↦ C(u', v)` has derivative
`ψ'(u) / ψ'(C(u, v))` at `u`, within `[0, 1]`; symmetrically, if `ψ` is differentiable within
`[0, 1]` at `v` and at `C(u, v)`, with `ψ'(C(u, v)) ≠ 0`, then `v' ↦ C(u, v')` has derivative
`ψ'(v) / ψ'(C(u, v))` at `v`, within `[0, 1]`. These are partial derivatives of `C` under the
stated hypotheses only: no convexity of `ψ` is assumed, so `C` need not be a copula (for
`ψ(t) = 1 - t²` it is not).

## Sources

- C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*, Biometrika 110 (2023), checked against the open-access preprint arXiv:2104.06872: Section 3, the formulas for `h_{T|C}` and `h_{C|T}` after equation (3.1), for a generator `ψ` and `0 < u, v < 1`, provided the derivatives and inverses in them exist; the edges `u = 1` and `v = 1` and the explicit conditions under which the derivatives exist are original to this formalization.
