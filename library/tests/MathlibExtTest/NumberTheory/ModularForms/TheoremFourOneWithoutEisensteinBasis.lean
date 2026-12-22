/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.TheoremFourOneWithoutEisensteinBasis

open CongruenceSubgroup ModularFormClass
open MetaMathlibExt MetaMathlibExt.DeligneSerre41 MetaMathlibExt.UniformBoundModL
open scoped MatrixGroups

-- Under the three hypotheses, the representation of a weight-one cusp form is irreducible: no
-- nonzero vector is an eigenvector of every `ρ(σ)`.
example (hDel : DeligneSerre67.Deligne61) (hCheb : ChebotarevDensity)
    (hΓ : ∀ (M : ℕ) [NeZero M], ModularForm.HasIntegralStructureGamma1 M 1)
    (N : ℕ) [NeZero N] (ε : DirichletCharacter ℂ N) (hε : ε (-1) = -1)
    (f : ModularForm (Gamma1 N) 1) (hf : f ≠ 0)
    (hfε : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ τ : UpperHalfPlane,
      f (γ • τ) =
        ε ((γ 1 1 : ℤ) : ZMod N) * ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) * f τ))
    (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ,
      qCoeff f (p * n) + ε (p : ZMod N) * (if p ∣ n then qCoeff f (n / p) else 0) =
        a p * qCoeff f n)
    (hc : ∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f) :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) ℂ,
      Continuous ρ ∧ (Set.range ρ).Finite ∧
      ∀ w : Fin 2 → ℂ, w ≠ 0 → ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ c : ℂ,
        (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).mulVec w ≠ c • w := by
  obtain ⟨ρ, hcont, hfin, -, hirr⟩ :=
    exists_galoisRep_of_weight_one' hDel hCheb hΓ N ε hε f hf hfε a ha
  exact ⟨ρ, hcont, hfin, hirr.2 hc⟩

-- Under the three hypotheses, the representation of a weight-one eigenform that is not a cusp form
-- is reducible: some nonzero vector is an eigenvector of every `ρ(σ)`; its traces at the Frobenius
-- elements over a prime `p ∤ N` are `a p`.
example (hDel : DeligneSerre67.Deligne61) (hCheb : ChebotarevDensity)
    (hΓ : ∀ (M : ℕ) [NeZero M], ModularForm.HasIntegralStructureGamma1 M 1)
    (N : ℕ) [NeZero N] (ε : DirichletCharacter ℂ N) (hε : ε (-1) = -1)
    (f : ModularForm (Gamma1 N) 1) (hf : f ≠ 0)
    (hfε : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ τ : UpperHalfPlane,
      f (γ • τ) =
        ε ((γ 1 1 : ℤ) : ZMod N) * ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) * f τ))
    (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ n : ℕ,
      qCoeff f (p * n) + ε (p : ZMod N) * (if p ∣ n then qCoeff f (n / p) else 0) =
        a p * qCoeff f n)
    (hnc : ¬∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f) :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) ℂ,
      Continuous ρ ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} →
          ∀ σ, IsArithFrobAt ℤ σ 𝔭 → (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).trace = a p) ∧
      ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∃ c : ℂ,
        (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).mulVec w = c • w := by
  obtain ⟨ρ, hcont, -, hfrob, hirr⟩ :=
    exists_galoisRep_of_weight_one' hDel hCheb hΓ N ε hε f hf hfε a ha
  refine ⟨ρ, hcont, fun p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ ↦ ((hfrob p hp hpN 𝔭 h𝔭 hp𝔭).2 σ hσ).1, ?_⟩
  by_contra h
  push Not at h
  exact hnc (hirr.1 h)
