/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SiegelInjectivityDiameterDef

open Complex Matrix

namespace Siegel

-- The injectivity diameter in coordinates on the Siegel upper half space.
example (g : ℕ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g) :
    injectivityDiameter τ = ⨅ mn : {mn : (Fin g → ℤ) × (Fin g → ℤ) // mn ≠ 0},
      √(((Int.cast ∘ mn.1.1 : Fin g → ℝ) + (τ.map re) *ᵥ (Int.cast ∘ mn.1.2)) ⬝ᵥ
          (τ.map im)⁻¹ *ᵥ ((Int.cast ∘ mn.1.1 : Fin g → ℝ) + (τ.map re) *ᵥ (Int.cast ∘ mn.1.2)) +
        (Int.cast ∘ mn.1.2 : Fin g → ℝ) ⬝ᵥ (τ.map im) *ᵥ (Int.cast ∘ mn.1.2)) :=
  injectivityDiameter_eq_iInf_sqrt_quadForm hτ

-- `ρ(τ) ≤ √N(m, n)` for every nonzero pair `(m, n)`.
example (g : ℕ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    (mn : {mn : (Fin g → ℤ) × (Fin g → ℤ) // mn ≠ 0}) :
    injectivityDiameter τ ≤
      √(((Int.cast ∘ mn.1.1 : Fin g → ℝ) + (τ.map re) *ᵥ (Int.cast ∘ mn.1.2)) ⬝ᵥ
          (τ.map im)⁻¹ *ᵥ ((Int.cast ∘ mn.1.1 : Fin g → ℝ) + (τ.map re) *ᵥ (Int.cast ∘ mn.1.2)) +
        (Int.cast ∘ mn.1.2 : Fin g → ℝ) ⬝ᵥ (τ.map im) *ᵥ (Int.cast ∘ mn.1.2)) := by
  rw [injectivityDiameter_eq_iInf_sqrt_quadForm hτ]
  refine ciInf_le ⟨0, ?_⟩ mn
  rintro _ ⟨_, rfl⟩
  exact Real.sqrt_nonneg _

-- The injectivity diameter is nonnegative.
example (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : 0 ≤ injectivityDiameter τ :=
  Real.iInf_nonneg fun _ ↦ Real.sqrt_nonneg _

-- In genus zero there is no nonzero pair, and the infimum over the empty index set is `0`.
example (τ : Matrix (Fin 0) (Fin 0) ℂ) : injectivityDiameter τ = 0 := by
  have : IsEmpty {mn : (Fin 0 → ℤ) × (Fin 0 → ℤ) // mn ≠ 0} :=
    ⟨fun mn ↦ mn.2 (Subsingleton.elim _ _)⟩
  exact Real.iInf_of_isEmpty _

end Siegel

#print axioms Siegel.injectivityDiameter_eq_iInf_sqrt_quadForm
