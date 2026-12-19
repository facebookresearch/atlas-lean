/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Multilinear.TensorNewton

/-! # Tests for the multilinear Newton iteration -/

open MultilinearSystem
open scoped Matrix

-- Order 3, dimension 2, the identity tensor, `b = 0`, `x = (1, 2)`: residual `(1, 4)`.
example : systemResidual (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] = ![1, 4] := by
  funext i
  fin_cases i <;> simp [systemResidual, tensorValue, tensorIdentity] ; norm_num

-- The active set at the selected second coordinate is the first coordinate.
private theorem activeIndices_example :
    activeIndices (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] 1 = {0} := by
  ext i
  fin_cases i <;> simp [mem_activeIndices, systemResidual, tensorValue, tensorIdentity]

private theorem active_zero_mem :
    (0 : Fin 2) ∈ activeIndices (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] 1 := by
  rw [activeIndices_example]
  exact Finset.mem_singleton_self 0

-- The restricted Jacobian is the `1 × 1` matrix `[2]`.
example : (restrictedJacobian (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] 1)
    ⟨0, active_zero_mem⟩ ⟨0, active_zero_mem⟩ = 2 := by
  simp [restrictedJacobian, jacobianMatrix_eq_map_regularFunctionJacobian,
    MvPolynomial.RegularFunction.Jacobian_apply, tensorPolynomial, tensorIdentity] ; norm_num

-- The Newton direction is `(-1 / 2, 0)`.
example : newtonDirection (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] 1
    = ![-1 / 2, 0] := by
  have hsum : ∀ (f : ↥(activeIndices (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] 1) → ℝ),
      ∑ x, f x = f ⟨0, active_zero_mem⟩ := by
    intro f
    apply Fintype.sum_eq_single
    intro ⟨b, hb⟩ hne
    rw [activeIndices_example] at hb
    exact absurd (Subtype.ext (Finset.mem_singleton.mp hb)) hne
  have hJ : (restrictedJacobian (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] 1)
      ⟨0, active_zero_mem⟩ ⟨0, active_zero_mem⟩ = 2 := by
    simp [restrictedJacobian, jacobianMatrix_eq_map_regularFunctionJacobian,
      MvPolynomial.RegularFunction.Jacobian_apply, tensorPolynomial, tensorIdentity] ; norm_num
  have hInv : (restrictedJacobian (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] 1)⁻¹
      = fun _ _ => (1 / 2 : ℝ) := by
    apply Matrix.inv_eq_right_inv
    ext ⟨a, ha⟩ ⟨b, hb⟩
    have ha0 : a = 0 := Finset.mem_singleton.mp (activeIndices_example ▸ ha)
    have hb0 : b = 0 := Finset.mem_singleton.mp (activeIndices_example ▸ hb)
    subst ha0
    subst hb0
    show (∑ k : ↥(activeIndices (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] 1),
      (restrictedJacobian (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] 1) ⟨0, ha⟩ k * (1 / 2 : ℝ)) = 1
    rw [hsum]
    show (restrictedJacobian (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] 1)
        ⟨0, active_zero_mem⟩ ⟨0, active_zero_mem⟩ * (1 / 2 : ℝ) = 1
    rw [hJ]
    norm_num
  have hval : ((restrictedJacobian (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] 1)⁻¹ *ᵥ
      (fun l : ↥(activeIndices (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] 1) =>
        systemResidual (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] l))
        ⟨0, active_zero_mem⟩ = 1 / 2 := by
    rw [hInv]
    show (∑ i : ↥(activeIndices (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] 1),
      (1 / 2 : ℝ) * systemResidual (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] ↑i) = 1 / 2
    rw [hsum]
    show (1 / 2 : ℝ) * systemResidual (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] 0 = 1 / 2
    simp [systemResidual, tensorValue, tensorIdentity]
  have hdir0 : newtonDirection (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] 1 (0 : Fin 2)
      = -1 / 2 := by
    unfold newtonDirection
    rw [dite_eq_left active_zero_mem, hval]
    norm_num
  have hdir1 : newtonDirection (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] 1 (1 : Fin 2)
      = 0 := by
    unfold newtonDirection
    split_ifs with h
    · simp [mem_activeIndices, systemResidual, tensorValue, tensorIdentity] at h
    · rfl
  funext i
  fin_cases i
  · show newtonDirection (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] 1 (0 : Fin 2)
        = ![-1 / 2, 0] (0 : Fin 2)
    rw [hdir0]
    simp
  · show newtonDirection (tensorIdentity (m := 3) (n := 2)) (0 : Fin 2 → ℝ) ![1, 2] 1 (1 : Fin 2)
        = ![-1 / 2, 0] (1 : Fin 2)
    rw [hdir1]
    simp
