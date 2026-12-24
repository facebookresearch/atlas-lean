/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.HenriciDistanceNormal
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Polynomial
open scoped Matrix.Norms.Frobenius ComplexOrder

namespace MathlibExtTest.Analysis.Matrix.HenriciDistanceNormal

-- The witness bounds the infimum over all normal matrices, with no spectral restriction.
example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    sInf {r : ℝ | ∃ N : Matrix (Fin n) (Fin n) ℂ, IsStarNormal N ∧ ‖A - N‖ ^ 4 = r} ≤
      ((n : ℝ) ^ 3 - n) / 12 * ‖A * star A - star A * A‖ ^ 2 := by
  obtain ⟨N, hn, _, hb⟩ := A.exists_normal_henrici_bound
  let S := {r : ℝ | ∃ M : Matrix (Fin n) (Fin n) ℂ, IsStarNormal M ∧ ‖A - M‖ ^ 4 = r}
  have hm : ‖A - N‖ ^ 4 ∈ S := ⟨N, hn, rfl⟩
  have hl : BddBelow S := ⟨0, fun _ ⟨M, _, h⟩ => h ▸ by positivity⟩
  exact (csInf_le hl hm).trans hb

-- A normal square-zero matrix vanishes: its Gram matrix is self-adjoint and squares to zero.
private lemma normal_sq_zero {N : Matrix (Fin 2) (Fin 2) ℂ} (hn : IsStarNormal N)
    (hp : N ^ 2 = 0) : N = 0 := by
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  change star (star N * N) * (star N * N) = 0
  rw [star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc N (star N),
    ← hn.star_comm_self.eq, Matrix.mul_assoc, ← sq, hp, Matrix.mul_zero, Matrix.mul_zero]

private abbrev J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

-- For the nonnormal Jordan block, zero is the only isospectral normal witness. Its cost 1
-- attains the bound ½ · 2 = 1. This is sharp for isospectral witnesses, not a claim that
-- deleting the upper entry gives a nearest normal matrix without the spectral constraint.
example : ∃ N : Matrix (Fin 2) (Fin 2) ℂ, IsStarNormal N ∧ N.charpoly = J.charpoly ∧
    N = 0 ∧ ‖J - N‖ ^ 4 = (1 / 2 : ℝ) * ‖J * star J - star J * J‖ ^ 2 := by
  obtain ⟨N, hn, hc, _⟩ := J.exists_normal_henrici_bound
  have hj : J.charpoly = X ^ 2 := by
    rw [charpoly_fin_two]; norm_num [J, trace, Fin.sum_univ_two, det_fin_two]
  have hp := N.aeval_self_charpoly
  rw [hc, hj, map_pow, aeval_X] at hp
  have hz := normal_sq_zero hn hp
  refine ⟨N, hn, hc, hz, ?_⟩
  have hC : J * star J - star J * J = !![1, 0; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [J, Matrix.mul_apply, Matrix.star_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [hz, sub_zero, hC, frobenius_norm_def, frobenius_norm_def, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow]
  norm_num [J, Fin.sum_univ_two, Real.sq_sqrt]

end MathlibExtTest.Analysis.Matrix.HenriciDistanceNormal
