/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Vec

/-! # Age and stage marginals of a vectorized matrix -/

public section

namespace WantedExt.Biology.VecPermutationWanted

open Matrix
open scoped BigOperators Kronecker

/-- **Age and stage marginals of the population vector.** For every `s × ω` population matrix
`N`, `(I_ω ⊗ 1_sᵀ) vec N` is the marginal age distribution `j ↦ ∑_i N_ij`, and
`(1_ωᵀ ⊗ I_s) vec N` is the marginal stage distribution `i ↦ ∑_j N_ij`. Both are instances of
Roth's identity `vec (R N C) = (Cᵀ ⊗ R) vec N` (Mathlib's `Matrix.kronecker_mulVec_vec`).

Source: H. Caswell, C. de Vries, N. Hartemink, G. Roth and S. F. van Daalen,
"Age × stage-classified demographic analysis: a comprehensive approach",
Ecological Monographs 88(4) (2018), 560–584, Box 1, Eqs. (26)–(27),
https://doi.org/10.1002/ecm.1306. -/
theorem ageStage_marginals (s ω : ℕ) :
    (∀ N : Matrix (Fin s) (Fin ω) ℝ,
      ((1 : Matrix (Fin ω) (Fin ω) ℝ) ⊗ₖ
        (fun (_ : Fin 1) (_ : Fin s) => (1 : ℝ))) *ᵥ vec N =
          fun p => ∑ i, N i p.1) ∧
    (∀ N : Matrix (Fin s) (Fin ω) ℝ,
      ((fun (_ : Fin 1) (_ : Fin ω) => (1 : ℝ)) ⊗ₖ
        (1 : Matrix (Fin s) (Fin s) ℝ)) *ᵥ vec N =
          fun p => ∑ j, N p.2 j) := by
  constructor
  · intro N
    change (1 ⊗ₖ Matrix.of (fun (_ : Fin 1) (_ : Fin s) => (1 : ℝ))) *ᵥ vec N = _
    rw [← Matrix.vec_mul_eq_mulVec]
    funext p
    simp [Matrix.vec, Matrix.mul_apply]
  · intro N
    change (Matrix.of (fun (_ : Fin 1) (_ : Fin ω) => (1 : ℝ)) ⊗ₖ 1) *ᵥ vec N = _
    rw [Matrix.kronecker_mulVec_vec, Matrix.one_mul]
    funext p
    simp [Matrix.vec, Matrix.mul_apply]

end WantedExt.Biology.VecPermutationWanted
