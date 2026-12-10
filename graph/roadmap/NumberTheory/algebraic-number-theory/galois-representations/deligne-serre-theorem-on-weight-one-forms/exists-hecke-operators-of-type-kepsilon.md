# Modular forms of type `(k, ε)` on `Γ₀(N)` and their Hecke eigenvectors

For a positive level `N`, integer weight `k`, and Dirichlet character `ε` with
`ε(-1) = (-1)^k`, the forms are the complex subspace `S` of modular forms on `Γ₁(N)`
satisfying `ModularForm.HasNebentypus ε`. The underlying `ModularForm` requires holomorphy on the
upper half-plane, slash invariance under `Γ₁(N)`, and holomorphy at every cusp.
Its integral slash translates have expansions in `exp(2πiz/N)` with nonnegative powers.
It is periodic with period one, and its expansion at infinity is in `q = exp(2πiz)`.
The cusp forms of this type are exactly those represented by a `CuspForm (Gamma1 N) k`,
equivalently those whose constant coefficient vanishes at every integral slash translate.
The transformation law with incompatible parity forces the zero form.

For every prime `p ∤ N` there is a complex-linear endomorphism `T_p` of `S` with expansion
`∑ c_{pn} qⁿ + ε(p) p^(k-1) ∑ c_n q^(pn)`. Thus its coefficient at `n`, including `n = 0`,
is `heckeTypeCoefficient N k ε f p n`, with `c_{n/p} = 0` when `p ∤ n`.
For an independently supplied eigenvalue `a`, `Module.End.HasEigenvector T_p a f` is
 equivalent to `f ≠ 0` and this coefficient being `a c_n` for every `n`.
The simultaneous condition uses the same nonzero form at all primes away from `N`.
No normalization or cuspidality is imposed on an eigenvector.

`DirichletCharacter ℂ N` is the units-group character extended by zero on nonunits;
for a matrix in `Γ₀(N)`, its lower-right entry is a unit modulo `N`.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, [§§1.1–1.6, pp. 507–509](https://doi.org/10.24033/asens.1277), especially §1.5 and formula (1.6.1). The nonzero eigenvector convention also appears in Théorème 4.1 (p. 513) and Proposition 5.1 (p. 518).
