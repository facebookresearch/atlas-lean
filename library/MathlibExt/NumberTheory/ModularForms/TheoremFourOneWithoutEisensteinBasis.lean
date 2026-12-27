/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinEigenvaluesWeightOne

/-!
# Théorème 4.1 of Deligne–Serre, conditional on three explicit hypotheses

* `MetaMathlibExt.DeligneSerre41.exists_galoisRep_of_weight_one'`: a weight-one eigenform of type
  `(1, ε)` has a Galois representation with the Frobenius traces `a_p` and determinants `ε(p)`,
  irreducible if and only if the form is a cusp form, assuming Deligne's Théorème 6.1, the
  Chebotarev density theorem and an integral structure on the weight-one forms. It does not assume
  that the weight-one forms decompose into cusp forms and Eisenstein series: Hecke's description
  of the eigenvalues of a form that is not a cusp form is the theorem
  `eisensteinEigenvaluesWeightOne`.
-/

@[expose] public section

open CongruenceSubgroup ModularFormClass
open scoped MatrixGroups
open MetaMathlibExt MetaMathlibExt.UniformBoundModL

namespace MetaMathlibExt.DeligneSerre41

/-- **Théorème 4.1 of Deligne–Serre, conditional on three explicit hypotheses.** Let `N ≥ 1`, let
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
Hecke's description of the eigenvalues is the theorem `eisensteinEigenvaluesWeightOne`.
Deligne and Serre state `ε(-1) = -1`, which holds automatically for every nonzero form of type
`(1, ε)` and is omitted here (derived here).

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Théorème 4.1 and (4.1.1), pp. 513–514, proved in §8. -/
theorem exists_galoisRep_of_weight_one' (hDel : DeligneSerre67.Deligne61)
    (hCheb : ChebotarevDensity)
    (hΓ : ∀ (M : ℕ) [NeZero M], ModularForm.HasIntegralStructureGamma1 M 1)
    (N : ℕ) [NeZero N] (ε : DirichletCharacter ℂ N)
    (f : ModularForm (Gamma1 N) 1) (hf : f ≠ 0)
    (hfε : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ τ : UpperHalfPlane,
      f (γ • τ) =
        ε ((γ 1 1 : ℤ) : ZMod N) * ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) * f τ))
    (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ,
      qCoeff f (p * n) + ε (p : ZMod N) * (if p ∣ n then qCoeff f (n / p) else 0) =
        a p * qCoeff f n) :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) ℂ,
      Continuous ρ ∧ (Set.range ρ).Finite ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} →
          (∀ σ ∈ 𝔭.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), ρ σ = 1) ∧
          ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ 𝔭 →
            (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).trace = a p ∧
              (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).det = ε (p : ZMod N)) ∧
      ((∀ w : Fin 2 → ℂ, w ≠ 0 →
          ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ c : ℂ,
            (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).mulVec w ≠ c • w) ↔
        ∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f) := by
  by_cases hc : ∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f
  · obtain ⟨ρ, h1, h2, h3, h4⟩ :=
      exists_galoisRep_of_cuspForm hDel hCheb hΓ N ε f hf hfε a ha hc
    exact ⟨ρ, h1, h2, h3, iff_of_true h4 hc⟩
  · obtain ⟨ρ, h1, h2, h3, h4⟩ :=
      exists_galoisRep_of_not_cuspForm_unconditional ε f hf
        (WeightOneGaloisBridges.hasNebentypus_of_law hfε) a ha hc
    exact ⟨ρ, h1, h2, h3, iff_of_false h4 hc⟩

end MetaMathlibExt.DeligneSerre41
