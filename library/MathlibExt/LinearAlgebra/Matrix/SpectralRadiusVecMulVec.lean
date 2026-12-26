/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMulComm

/-!
# Spectral radius of a rank-one matrix

For complex vectors $u$ and $v$, the matrix $u v^{\mathsf T}$ has spectral radius $|v \cdot u|$
(`Matrix.spectralRadius_vecMulVec`).

## Implementation notes

$u v^{\mathsf T}$ is the product of the column $u$ and the row $v^{\mathsf T}$, whose product in
the other order is the $1 \times 1$ matrix $(v \cdot u)$, and $A B$ and $B A$ have the same
spectral radius (`Matrix.spectralRadius_mul_comm`).
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Matrix

variable {n : Type*} [Fintype n]

/-- **Spectral radius of a rank-one matrix.** Let $u$ and $v$ be complex vectors indexed by a
finite set. The square matrix $u v^{\mathsf T}$, whose $(i, j)$ entry is $u_i v_j$, has spectral
radius $|v \cdot u|$, the modulus of $\sum_i v_i u_i$; the spectral radius of a square complex
matrix is the largest modulus of its eigenvalues ($0$ for the empty matrix).

Source: derived here. -/
theorem spectralRadius_vecMulVec (u v : n → ℂ) :
    spectralRadius ℂ (vecMulVec u v) = (‖v ⬝ᵥ u‖₊ : ℝ≥0∞) := by
  rw [vecMulVec_eq Unit, spectralRadius_mul_comm, replicateRow_mul_replicateCol]
  have h : (of fun _ _ => v ⬝ᵥ u : Matrix Unit Unit ℂ) =
      algebraMap ℂ (Matrix Unit Unit ℂ) (v ⬝ᵥ u) := by
    ext
    simp [algebraMap_matrix_apply]
  rw [h, spectralRadius, quasispectrum_eq_spectrum_union_zero, spectrum.scalar_eq,
    Set.union_singleton, iSup_insert, iSup_singleton]
  simp [eNorm_eq_nnNorm]

end Matrix
