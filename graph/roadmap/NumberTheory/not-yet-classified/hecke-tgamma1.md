# The Hecke operator `T_p` preserves type `(k, ε)`

Let `N ≥ 1`, let `p` be a prime not
dividing `N`, let `ε` be a Dirichlet character modulo `N`, and let `f` be a modular form of weight
`k` on `Γ₁(N)` of type `(k, ε)` on `Γ₀(N)`, that is `f ∣[k] γ = ε(d) f` for every
`γ = (a b; c d) ∈ Γ₀(N)` (`ModularForm.HasNebentypus`). Then `T_p f`, the double coset operator
`f ∣ [Γ₁(N) (1 0; 0 p) Γ₁(N)]_k` (`ModularForm.heckeTGamma1`), is again of type `(k, ε)`.

The double coset `Γ₁(N) (1 0; 0 p) Γ₁(N)` is the set `Δ_p` of integral matrices of determinant `p`
congruent to `(1 *; 0 p)` modulo `N` (`CuspForm.doubleCoset_diag_Gamma1_eq`). For `γ ∈ Γ₀(N)`,
conjugation by `γ` preserves `Γ₁(N)` and `Δ_p`, since it preserves the diagonal modulo `N`
(`conj_mem_Gamma1_of_mem_Gamma0`, `conj_mem_heckeSetGamma1`). So if the right cosets
`Γ₁(N) a`, `a ∈ t`, decompose `Δ_p`, so do the `Γ₁(N) γ⁻¹ a γ`, and by the independence of the
representatives (`coe_doubleCosetMap_eq_sum`)

$$(T_p f) \mid_k \gamma = \sum_{a \in t} f \mid_k \gamma (\gamma^{-1} a \gamma)
  = \varepsilon(d) \sum_{a \in t} f \mid_k \gamma^{-1} a \gamma = \varepsilon(d)\, T_p f.$$

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, §1.6, p. 509 (the operator `T_p`, formula (1.6.1), and the statement that it preserves type `(k, ε)`, given there without proof); the proof here is worked out.
