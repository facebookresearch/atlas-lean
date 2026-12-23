/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Multiplication in a Heisenberg exponent equation

We compute in the ambient special linear group: the integer Heisenberg group is its
subgroup of upper unitriangular matrices of size three.
-/

namespace Matrix.SpecialLinearGroup

/-- In the integer Heisenberg group of upper unitriangular $3 \times 3$ matrices, let
$A = I + e_{12}$, $B = I + e_{23}$ and $C = I + e_{13}$, where $e_{ij}$ is the matrix unit
in row $i$, column $j$ (numbered from one). For arbitrary integers $u,v,w$, not necessarily
distinct, the equation
$B^u A^v (B^{-1})^u (A^{-1})^v C^w = I$ holds if and only if $uv = w$.

Source: [D. König, M. Lohrey and G. Zetzsche, *Knapsack and subset sum problems in nilpotent,
polycyclic, and co-context-free groups*, Contemporary Mathematics 677 (2016)
(arXiv:1507.05145v1, §6.1, proof of Proposition 6.2, Case 1,
p. 11) (not read; unverified)][konig2016knapsack]. -/
public lemma heisenberg_zpow_eq_one_iff (u v w : ℤ) :
    let A := transvection (show (0 : Fin 3) ≠ 1 by decide) (1 : ℤ)
    let B := transvection (show (1 : Fin 3) ≠ 2 by decide) (1 : ℤ)
    let C := transvection (show (0 : Fin 3) ≠ 2 by decide) (1 : ℤ)
    B ^ u * A ^ v * (B⁻¹) ^ u * (A⁻¹) ^ v * C ^ w = 1 ↔ u * v = w := by
  intro A B C
  have hp {i j : Fin 3} (h : i ≠ j) (n : ℤ) :
      transvection h (1 : ℤ) ^ n = transvection h n := by
    induction n using Int.induction_on with
    | zero => rw [zpow_zero, transvection_coeff_zero]
    | succ n ih => rw [zpow_add, ih, zpow_one, transvection_add]
    | pred n ih => rw [sub_eq_add_neg, zpow_add, ih, zpow_neg, zpow_one, transvection_inv,
        transvection_add]
  -- Moving the inverse powers across leaves just the two orders of multiplication.
  rw [inv_zpow, inv_zpow, mul_assoc (B ^ u * A ^ v), ← mul_inv_rev, mul_eq_one_iff_eq_inv,
    mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  have hswap : A ^ v * B ^ u = C ^ (u * v) * (B ^ u * A ^ v) := by
    apply Subtype.ext
    simp [A, B, C, hp, transvection_coe, Matrix.mul_add, Matrix.add_mul, mul_comm,
      add_assoc, add_comm, add_left_comm]
  rw [hswap, mul_right_cancel_iff]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  simpa [C, hp, transvection_coe] using congrArg (fun M => M.1 0 2) h.symm

end Matrix.SpecialLinearGroup
