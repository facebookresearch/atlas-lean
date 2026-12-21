/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Tactic.Abel

/-!
# The twisted commutator of two skew derivations

Let `σ` be an algebra automorphism and `D₁`, `D₂` be `σ`-skew derivations
(`D (a b) = D a · σ b + σ a · D b`). Then the twisted commutator
`Φ x = σ (D₁ (σ⁻¹ (D₂ (σ⁻¹ x)))) - σ (D₂ (σ⁻¹ (D₁ (σ⁻¹ x))))` is again a `σ`-skew derivation.

## Main declarations

* `AlgEquiv.skew_derivation_twisted_commutator`
-/

@[expose] public section

namespace AlgEquiv

/-- For `σ`-skew derivations `D₁`, `D₂`, the twisted commutator
`x ↦ σ (D₁ (σ⁻¹ (D₂ (σ⁻¹ x)))) - σ (D₂ (σ⁻¹ (D₁ (σ⁻¹ x))))` satisfies the `σ`-skew Leibniz rule. -/
theorem skew_derivation_twisted_commutator {k A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    (σ : A ≃ₐ[k] A)
    (D₁ D₂ : A →ₗ[k] A)
    (hD₁ : ∀ a b : A, D₁ (a * b) = D₁ a * σ b + σ a * D₁ b)
    (hD₂ : ∀ a b : A, D₂ (a * b) = D₂ a * σ b + σ a * D₂ b) :
    ∀ a b : A,
      (σ (D₁ (σ.symm (D₂ (σ.symm (a * b))))) - σ (D₂ (σ.symm (D₁ (σ.symm (a * b)))))) =
      (σ (D₁ (σ.symm (D₂ (σ.symm a)))) - σ (D₂ (σ.symm (D₁ (σ.symm a))))) * σ b +
      σ a * (σ (D₁ (σ.symm (D₂ (σ.symm b)))) - σ (D₂ (σ.symm (D₁ (σ.symm b))))) := by
  intro a b
  have hss : ∀ x : A, σ (σ.symm x) = x := σ.apply_symm_apply
  have hsm : σ.symm (a * b) = σ.symm a * σ.symm b := map_mul σ.symm a b
  have hD₂ab : D₂ (σ.symm a * σ.symm b) = D₂ (σ.symm a) * b + a * D₂ (σ.symm b) := by
    rw [hD₂, hss, hss]
  have hD₁ab : D₁ (σ.symm a * σ.symm b) = D₁ (σ.symm a) * b + a * D₁ (σ.symm b) := by
    rw [hD₁, hss, hss]
  have hs_D₂ : σ.symm (D₂ (σ.symm (a * b))) =
      σ.symm (D₂ (σ.symm a)) * σ.symm b + σ.symm a * σ.symm (D₂ (σ.symm b)) := by
    rw [hsm, hD₂ab, map_add, map_mul, map_mul]
  have hfull₁ : D₁ (σ.symm (D₂ (σ.symm (a * b)))) =
      D₁ (σ.symm (D₂ (σ.symm a))) * b + D₂ (σ.symm a) * D₁ (σ.symm b) +
      (D₁ (σ.symm a) * D₂ (σ.symm b) + a * D₁ (σ.symm (D₂ (σ.symm b)))) := by
    rw [hs_D₂, map_add, hD₁, hD₁, hss, hss, hss, hss]
  have hD₁ab' : D₁ (σ.symm (a * b)) = D₁ (σ.symm a) * b + a * D₁ (σ.symm b) := by
    rw [hsm, hD₁ab]
  have hs_D₁ : σ.symm (D₁ (σ.symm (a * b))) =
      σ.symm (D₁ (σ.symm a)) * σ.symm b + σ.symm a * σ.symm (D₁ (σ.symm b)) := by
    rw [hD₁ab', map_add, map_mul, map_mul]
  have hfull₂ : D₂ (σ.symm (D₁ (σ.symm (a * b)))) =
      D₂ (σ.symm (D₁ (σ.symm a))) * b + D₁ (σ.symm a) * D₂ (σ.symm b) +
      (D₂ (σ.symm a) * D₁ (σ.symm b) + a * D₂ (σ.symm (D₁ (σ.symm b)))) := by
    rw [hs_D₁, map_add, hD₂, hD₂, hss, hss, hss, hss]
  rw [hfull₁, hfull₂]
  simp only [map_add, map_mul, sub_mul, mul_sub]
  abel

end AlgEquiv
