# Dual Cotangent Space Equiv Alg Hom Dual Number

Let `R` be a local `k`-algebra whose residue field is `k`. The `k`-linear forms on the
cotangent space `𝔪/𝔪²` of `R` correspond bijectively to the `k`-algebra maps `R → k[ε]` to the dual
numbers: a form `f` gives the map `r ↦ c(r) + f([r - c(r)]) ε`, where `c(r) ∈ k` has the same
residue as `r`, and a map `φ` gives the form `[m] ↦` the `ε`-coefficient of `φ m`.

This adapts the local step of the proof of Tag 0B2D in the Stacks project (version of 14 July 2026,
commit `4ac4815`), which reads: "Let `(A, 𝔪, κ)` be a local ring over a field `k`. … any
`A`-linear map `ξ : Ω_{A/k} → κ` comes from a unique `k`-algebra map `φ : A → κ[ε]` agreeing with
the canonical map `c : A → κ` modulo `ε`." Here `κ = k`, and every `k`-algebra map `R → k[ε]`
qualifies, since the reduction is automatic (`fst_eq_zero_of_mem`).
