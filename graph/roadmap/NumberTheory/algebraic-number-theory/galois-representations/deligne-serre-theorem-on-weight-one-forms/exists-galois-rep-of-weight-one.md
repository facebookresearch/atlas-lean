# Théorème 4.1 of Deligne–Serre, conditional on three explicit hypotheses

Let `N ≥ 1`, let
`ε` be a Dirichlet character mod `N`, and let `f ≠ 0` be a form of weight one on
`Γ₁(N)` with nebentypus `ε` on `Γ₀(N)` that is an eigenvector of the `T_p`, `p ∤ N`, with
eigenvalues `a p`. Then there is a continuous representation `ρ : Gal(ℚ̄/ℚ) → GL₂(ℂ)` with finite
image, trivial on the inertia groups at the primes `p ∤ N`, with `Tr ρ(σ) = a p` and
`det ρ(σ) = ε(p)` for every arithmetic Frobenius element `σ` at a maximal ideal of `Z̄` over
`p ∤ N`; it is irreducible (no line of `ℂ²` is stable under every `ρ(σ)`) if and only if `f` is a
cusp form. The hypotheses on `f` and the conclusion are those of
`ModularForm.exists_galoisRep_trace_det_frob_of_weight_one`.

This is conditional on three explicit hypotheses: Deligne's Théorème 6.1 (`Deligne61`); the
Chebotarev density theorem (`ChebotarevDensity`); and, at every positive level `M`, an integral
structure on the modular forms of weight one on `Γ₁(M)` (`ModularForm.HasIntegralStructureGamma1`),
where Proposition 2.7 of Deligne–Serre (p. 512) gives the lattice and its base change,
(2.7.1)–(2.7.2), for cusp forms only, and the complex spanning that
`ModularForm.HasIntegralStructureGamma1` also asks for all modular forms is an additional
hypothesis. It does not assume that the forms of weight one decompose into cusp forms and
Eisenstein series: that, at every positive level `M` and for every character `χ` mod `M`, each
form of type `(1, χ)` agrees on its positive `q`-coefficients with a cusp form plus a finite
combination of the twisted divisor sums `n ↦ ∑_{d ∣ n} ψ(n/d) φ(d)`, for characters `ψ` and `φ`
of levels dividing `M` with `ψ φ = χ`, and of their dilations by the divisors `t` of `M`, and
that a cusp form of this shape is zero. A cusp form is `exists_galoisRep_of_cuspForm`
(§8.2–8.7), and any other form is `exists_galoisRep_of_not_cuspForm_unconditional` (§8.1), where
Hecke's description of the eigenvalues is the theorem `eisensteinEigenvaluesWeightOne`. Deligne and Serre state `ε(-1) = -1`, which holds automatically for every nonzero form of type `(1, ε)` and is omitted here (derived here).

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, Théorème 4.1 and (4.1.1), pp. 513–514, proved in §8.
