/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.OrthogonalMatrixForm

/-!
# Tests for the matrix form of an orthogonal transformation
-/

@[expose] public section

open scoped Matrix

namespace MathlibExtTest.Analysis.InnerProductSpace.OrthogonalMatrixForm

-- The `2 × 2` rotation matrix of angle `θ` is a rotation block in the sense of the definition.
example (θ : ℝ) :
    Matrix.IsRotationBlockMatrix θ !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
  intro p q
  fin_cases p <;> fin_cases q <;> simp

-- The `1 × 1` block `!![-1]` is the rotation block of angle `π`.
example : Matrix.IsRotationBlockMatrix Real.pi !![(-1 : ℝ)] := by
  intro p q
  fin_cases p; fin_cases q; simp

-- The normal form of an orthogonal matrix of size 3, with the blocks placed consecutively.
example (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    ∃ P ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∃ (k : ℕ) (d : Fin k → ℕ) (θ : Fin k → ℝ)
      (hsum : ∑ i, d i = 3) (R : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℝ),
      Monotone θ ∧ Pᵀ * A * P = Matrix.reindex (finSigmaFinEquiv.trans (finCongr hsum))
        (finSigmaFinEquiv.trans (finCongr hsum)) (Matrix.blockDiagonal' R) := by
  obtain ⟨P, hP, k, d, θ, hsum, R, hmono, -, -, h⟩ :=
    Matrix.exists_mem_orthogonalGroup_transpose_mul_mul_eq_reindex_blockDiagonal' A hA
  exact ⟨P, hP, k, d, θ, hsum, R, hmono, h⟩

-- The definition is not vacuous in size 3: outside the leading `2 × 2` corner, the off-diagonal
-- entries vanish.
example (θ : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (h : Matrix.IsRotationBlockMatrix θ R) :
    R 2 1 = 0 := by
  rw [h]
  simp

-- For a linear isometry, the sorted angles of the matrix form are its torsion angles.
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (T : V ≃ₗᵢ[ℝ] V) : ∃ (k : ℕ) (θ : Fin k → ℝ), Monotone θ ∧
      (Finset.univ : Finset (Fin k)).val.map θ = T.torsionAngles := by
  obtain ⟨k, -, -, θ, -, -, -, hmono, -, hθ, -⟩ :=
    T.exists_orthonormalBasis_toMatrix_eq_blockDiagonal'
  exact ⟨k, θ, hmono, hθ⟩

end MathlibExtTest.Analysis.InnerProductSpace.OrthogonalMatrixForm
