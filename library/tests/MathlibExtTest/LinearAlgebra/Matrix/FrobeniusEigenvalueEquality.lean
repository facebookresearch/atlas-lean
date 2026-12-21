/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FrobeniusEigenvalueEquality

open Module Matrix WithLp
open scoped Matrix.Norms.Frobenius

namespace MathlibExtTest.LinearAlgebra.Matrix.FrobeniusEigenvalueEquality

-- Every complex scalar and every unit direction, not only coordinate projections, attain equality.
example {n : Type*} [Fintype n] [DecidableEq n] (z : ℂ) (u : EuclideanSpace ℂ n) (hu : ‖u‖ = 1) :
    ‖z • vecMulVec u.ofLp (star u.ofLp)‖ = ‖z‖ := by
  let P := vecMulVec u.ofLp (star u.ofLp)
  have hdot : star u.ofLp ⬝ᵥ u.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hu]
    simp
  have hPu : P.toEuclideanLin u = u := by
    apply (WithLp.linearEquiv 2 ℂ (n → ℂ)).injective
    change P *ᵥ u.ofLp = u.ofLp
    rw [vecMulVec_mulVec, hdot, MulOpposite.op_one, one_smul]
  have h : End.HasEigenvalue (z • P).toEuclideanLin z := by
    apply End.hasEigenvalue_of_hasEigenvector (x := u)
    refine ⟨End.mem_eigenspace_iff.mpr ?_, fun hz ↦ ?_⟩
    · rw [map_smul, LinearMap.smul_apply, hPu]
    · simp [hz] at hu
  exact ((z • P).frobenius_norm_eq_norm_eigenvalue_iff h).mpr ⟨u, hu, rfl⟩

-- A rank-one matrix with eigenvalue 1 need not attain the bound: an off-diagonal entry matters.
example (c : ℂ) (hc : c ≠ 0) : ‖(!![1, c; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖ ≠ 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, c; 0, 0]
  let e : EuclideanSpace ℂ (Fin 2) := toLp 2 ![1, 0]
  have h : End.HasEigenvalue A.toEuclideanLin 1 := by
    apply End.hasEigenvalue_of_hasEigenvector (x := e)
    refine ⟨End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · rw [one_smul]
      apply (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).injective
      change A *ᵥ ![1, 0] = ![1, 0]
      ext i
      fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro hz
      have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) hz
      simp [e] at this
  intro ha
  obtain ⟨u, _, hA⟩ := (A.frobenius_norm_eq_norm_eigenvalue_iff h).mp (by simpa using ha)
  rw [one_smul] at hA
  have h01 := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ ↦ B 0 1) hA
  have h10 := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ ↦ B 1 0) hA
  change c = u 0 * star (u 1) at h01
  change 0 = u 1 * star (u 0) at h10
  apply hc (h01.trans ?_)
  simpa only [star_mul, star_star, star_zero] using (congrArg star h10).symm

end MathlibExtTest.LinearAlgebra.Matrix.FrobeniusEigenvalueEquality
