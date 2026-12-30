# Cross Monotone

For a finite set `E` with `n = |E|`, a positive probability mass `μ` on `{0, 1}^E`
(`∑ ω, μ ω = 1`), a bijection `σ : Fin n ≃ E`, and `f : {0, 1}^E → ℝ` with `|f| ≤ 1`, the
predicate `acp_TailCondLaw μ σ f` holds: for every step `t < n` (with `e = σ t`) and every real
prefix `A` on indices `< t`, integrating over independent uniform `[0, 1]` labels `B` on indices
`t, …, n - 1` joined with `A` (even for `s = t + 1`), the integrals of the two diagonal fibre
terms `fiberDiag μ σ f e t` and `fiberDiag μ σ f e (t + 1)` both equal the `μ`-expectation
`E_μ[f(ω) · ω_e]` (with `ω_e` the open-coordinate indicator of `e`), and the integrals of the two
cross fibre terms `fiberCross μ σ f e t (t + 1)` and `fiberCross μ σ f e (t + 1) t` are both at
least the product of `μ`-expectations `E_μ[f] · E_μ[ω_e]`.
