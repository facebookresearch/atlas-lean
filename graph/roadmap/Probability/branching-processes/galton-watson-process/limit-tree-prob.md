# Johnston's expression for the coalescent tree of a supercritical branching process

(Johnston 2019, Theorem 3.5; Cheek 2022, (1)), for the density-independent process with rates
`rate`, a sample size `m`, times `t 0, …, t r` and partitions `γ 0, …, γ r` of `Fin m`:

```
(-1)^m e^{-m λ t_r} / (1 - ψ(∞)) * ∫_0^∞ v^{m-1} / (m-1)!
    * ∏_{i < r} ∏_{Γ ∈ γ_i} H^{(b_i(Γ))}_{t_{i+1} - t_i}(ψ(e^{-λ t_{i+1}} v))
    * ∏_{Γ ∈ γ_r} ψ^{(#Γ)}(e^{-λ t_r} v) dv,
```

where `λ = growthRate rate`, `ψ = laplaceLimit rate`, `ψ(∞) = laplaceLimitAtTop rate`,
`H_t = sizePGF rate t`, `b_i(Γ) = blockCount (γ (i + 1)) Γ`, the derivatives are
`iteratedDeriv` and the integral is over `(0, ∞)`. Johnston and Cheek use it for
`0 = t 0 < t 1 < ⋯ < t r`, `γ 0` the partition with one block and each `γ (i + 1)` refining
`γ i`.
