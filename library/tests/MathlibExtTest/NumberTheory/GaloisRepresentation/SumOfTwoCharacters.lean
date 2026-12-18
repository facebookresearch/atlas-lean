/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GaloisRepresentation.SumOfTwoCharacters

open DirichletCharacter

-- The trivial character sends every element of `Gal(ℚ̄/ℚ)` to `1`.
example (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    ((1 : DirichletCharacter ℚ 5).galoisChar σ : ℚ) = 1 := by
  simp [galoisChar]

-- The representation of a sum of two characters, with values in `ℚ_ℓ` through `ℤ_ℓ ⊆ ℚ_ℓ`:
-- its trace at an element acting as `ζ ↦ ζ ^ 2` on the roots of unity of odd order.
example (ψ ψ' : DirichletCharacter ℚ 5) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hσ : ∀ (m : ℕ) (ζ : AlgebraicClosure ℚ), Nat.Coprime 2 m → ζ ^ m = 1 → σ ζ = ζ ^ 2) :
    Matrix.trace (sumRep ψ ψ' (algebraMap ℚ ℚ_[3]) 3 (PadicInt.Coe.ringHom) 2 σ :
        Matrix (Fin 2) (Fin 2) ℚ_[3]) =
      algebraMap ℚ ℚ_[3] (ψ 2) + algebraMap ℚ ℚ_[3] (ψ' 2) * (2 : ℕ) := by
  have := ((sumRep_spec ψ ψ' (algebraMap ℚ ℚ_[3]) 3 PadicInt.Coe.ringHom
    continuous_subtype_val 2).2.2 2 Nat.prime_two (by decide) (by decide)).2 σ hσ
  simpa using this.1

-- Over a field with `(ℓ : k) ≠ 0`, the identity acts on the `ℓ`-power roots of unity as
-- `ζ ↦ ζ ^ 1`, so `χ_ℓ(1) = 1`.
example (k : Type*) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    (Field.ellAdicCyclotomicCharacter k ℓ 1 : ℤ_[ℓ]) = (1 : ℕ) :=
  Field.ellAdicCyclotomicCharacter_eq_natCast k ℓ hℓ 1 fun _ ζ _ => by simp
