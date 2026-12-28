/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Basic.Real.Basic

/-!
# Generalized Householder matrices

The matrix `I - βkkᵀ` acts on a vector by subtracting a scalar multiple of `k`. Its determinant
follows from the rank-one determinant lemma. The normalization of `k` does not enter either
identity; for `β = 2` the formula specializes to the Householder matrix used in QR.

## References

* [Grazzi et al., *Unlocking state-tracking in linear RNNs through negative eigenvalues*
  (§4.2–4.3, Eqs. (2)–(3), p. 6)][grazzi2025statetracking].
-/

@[expose] public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The generalized Householder matrix `I - βkkᵀ` over `ℝ`. The formula also allows non-unit
normals. In that case its effective coefficient is `β` times the squared Euclidean norm of `k`.

Source: [Grazzi et al., *Unlocking state-tracking in linear RNNs through negative eigenvalues*
(§4.3, Eq. (3), p. 6, unit normal)][grazzi2025statetracking]. -/
def generalizedHouseholder (β : ℝ) (k : ι → ℝ) : Matrix ι ι ℝ :=
  1 - β • vecMulVec k k

/- Applying the rank-one correction needs just one dot product, regardless of normalization. -/
lemma generalizedHouseholder_mulVec (β : ℝ) (k x : ι → ℝ) :
    generalizedHouseholder β k *ᵥ x = x - (β * (k ⬝ᵥ x)) • k := by
  rw [generalizedHouseholder, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, smul_smul]

/- The rank-one determinant formula, with the sign absorbed into the first vector. -/
lemma det_generalizedHouseholder (β : ℝ) (k : ι → ℝ) :
    (generalizedHouseholder β k).det = 1 - β * (k ⬝ᵥ k) := by
  rw [generalizedHouseholder, sub_eq_add_neg, ← neg_smul, ← smul_vecMulVec,
    vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul]
  simp [smul_eq_mul, sub_eq_add_neg]

end Matrix
