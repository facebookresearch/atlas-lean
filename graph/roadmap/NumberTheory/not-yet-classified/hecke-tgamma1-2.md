# The Hecke operator `T_p` on modular forms on `Γ₁(N)`

For `N ≥ 1` and a prime `p`,
`heckeTGamma1 hp f` is the double coset operator `f ↦ f ∣ [Γ₁(N) (1 0; 0 p) Γ₁(N)]_k`
(`ModularForm.doubleCosetMap` at `(1 0; 0 p)`): for a decomposition `Γ₁(N) (1 0; 0 p) Γ₁(N) =
⊔_{a ∈ t} Γ₁(N) a` into right cosets, it is `∑_{a ∈ t} f ∣[k] a`
(`ModularForm.coe_doubleCosetMap_eq_sum`).

Normalisation: the slash action is Mathlib's, which for `det g > 0` is
`(f ∣[k] g)(τ) = det(g)^(k-1) (cτ + d)^(-k) f(gτ)`; the factor `det(g)^(k-1)` is included. The
definition allows every prime `p`. Deligne–Serre define `T_p` for `p ∤ N` by its `q`-expansion,
formula (1.6.1), and for `p ∣ N` the corresponding operator is `U_p` (1.6.2), not `T_p`. For
`p ∤ N`, `heckeTGamma1` acts on the `q`-expansion of a form of type `(k, ε)` by (1.6.1)
(`ModularForm.qCoeff_heckeTGamma1`).

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, §1.6, p. 509 ((1.6.1) and (1.6.2)); J. S. Milne, *Modular Functions and Modular Forms*, v1.31, Lemma 5.30 and its proof, p. 80, for the decomposition into right cosets.
