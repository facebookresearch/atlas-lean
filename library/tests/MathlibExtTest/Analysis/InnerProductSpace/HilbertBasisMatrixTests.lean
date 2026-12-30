/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.HilbertBasisMatrix

@[expose] public section

/-!
# Client tests for Hilbert-basis matrix representations and picture equivalence

Smoke tests exercising matrix entries, matrix multiplication, self-adjointness,
Schrödinger–Heisenberg picture equivalence, diagonal unitary evolution, and axiom audits.
-/

set_option autoImplicit false

open InnerProductSpace
open MathlibExt.Analysis.InnerProductSpace.HilbertBasisMatrix
open scoped lp

section Tests

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

example (b : HilbertBasis ι ℂ H) (A B : H →L[ℂ] H) (m n : ι) :
    matrixEntry b (A.comp B) m n = ∑' k, matrixEntry b A m k * matrixEntry b B k n :=
  matrixEntry_comp_eq_tsum b A B m n

example (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :
    IsSelfAdjoint A ↔ ∀ m n, matrixEntry b A m n = starRingEnd ℂ (matrixEntry b A n m) :=
  isSelfAdjoint_iff_matrixEntry_hermitian b A

example (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (t : ℝ) (A : H →L[ℂ] H) (ψ : H) :
    ⟪schrodingerState U t ψ, A (schrodingerState U t ψ)⟫_ℂ =
      ⟪ψ, heisenbergOp U t A ψ⟫_ℂ :=
  inner_schrodingerState_eq_heisenbergOp U t A ψ ψ

example (E : ι → ℝ) (ℏ : ℝ) (c : ℓ²(ι, ℂ)) :
    Continuous (fun t : ℝ => diagUnitary E ℏ t c) :=
  continuous_diagUnitary E ℏ c

example (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :
    ‖b.repr.conjStarAlgEquiv A‖ = ‖A‖ :=
  norm_conjStarAlgEquiv b A

example (E : ℕ → ℝ) (ℏ : ℝ) (c : ℓ²(ℕ, ℂ)) :
    diagUnitary E ℏ 0 c = c :=
  diagUnitary_zero E ℏ c

example (b : HilbertBasis ℕ ℂ H) :
    matrixEntry b (ContinuousLinearMap.id ℂ H) 0 0 = 1 := by
  simp

example (b : HilbertBasis ℕ ℂ H) :
    matrixEntry b (ContinuousLinearMap.id ℂ H) 0 1 = 0 := by
  simp

end Tests

#print axioms hasSum_matrixEntry_mul_repr
#print axioms hasSum_matrixEntry_comp
#print axioms isSelfAdjoint_iff_matrixEntry_hermitian
#print axioms ext_matrixEntry_iff
#print axioms norm_conjStarAlgEquiv
#print axioms inner_schrodingerState_eq_heisenbergOp
#print axioms continuous_diagUnitary
#print axioms hasDerivAt_diagUnitary
#print axioms matrixEntry_heisenbergOp_basisDiagUnitary
#print axioms hasDerivAt_matrixEntry_heisenbergOp_basisDiagUnitary
