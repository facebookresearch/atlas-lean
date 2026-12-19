/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.QuantumInformation.Finite.SingleQubitEuler
import MathlibExt.LinearAlgebra.Matrix.SpecialUnitaryFinTwo
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Single-qubit ABC decomposition

The two products below differ only by conjugating the middle factor by Pauli $X$.

## References

* [A. Barenco et al., *Elementary gates for quantum computation*
  (§4, Lemmas 4.1–4.3, including the definitions and proof of Lemma 4.3)][barenco1995elementary].
-/

public section

namespace MathlibExt.QuantumInformation.SingleQubitEuler

open Matrix

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "SU₂" => specialUnitaryGroup (Fin 2) ℂ

/-- **ABC decomposition.** Given $W \in SU(2)$, one can choose $A,B,C \in SU(2)$ so that
$ABC=I$ and $AXBXC=W$, where $X$ exchanges the two basis states.
For any real angles with $W=R_z(\alpha)R_y(\theta)R_z(\beta)$, one such choice is
$A=R_z(\alpha)R_y(\theta/2)$, $B=R_y(-\theta/2)R_z(-(\alpha+\beta)/2)$ and
$C=R_z((\beta-\alpha)/2)$. Then $ABC=R_z(\alpha)R_z(-\alpha)$, while $XBX$ has
both angles of $B$ negated. The rotations use the positive sine in the upper right of $R_y$
and the positive half-angle in the first diagonal phase of $R_z$.

Source: [A. Barenco et al., *Elementary gates for quantum computation*
(§4, Lemmas 4.1–4.3, including the definitions and proof of Lemma 4.3)][barenco1995elementary]. -/
lemma abc_decomposition (W : Mat₂) (hW : W ∈ SU₂) :
    (∃ A B C : Mat₂, A ∈ SU₂ ∧ B ∈ SU₂ ∧ C ∈ SU₂ ∧
      A * B * C = 1 ∧ A * bitFlip * B * bitFlip * C = W) ∧
    ∀ α θ β : ℝ, W = rotationZ α * rotationY θ * rotationZ β →
      let A := rotationZ α * rotationY (θ / 2)
      let B := rotationY (-(θ / 2)) * rotationZ (-((α + β) / 2))
      let C := rotationZ ((β - α) / 2)
      A ∈ SU₂ ∧ B ∈ SU₂ ∧ C ∈ SU₂ ∧
      A * B * C = rotationZ α * rotationZ (-α) ∧ A * B * C = 1 ∧
      bitFlip * B * bitFlip = rotationY (θ / 2) * rotationZ ((α + β) / 2) ∧
      A * bitFlip * B * bitFlip * C = W := by
  obtain ⟨_, euler, y_add, z_add, x_y, x_z⟩ := euler_decomposition
  refine (and_iff_right_of_imp ?_).mpr ?_
  · intro explicit
    obtain ⟨α, θ, β, h⟩ := euler W hW
    obtain ⟨hA, hB, hC, _, hI, _, hX⟩ := explicit α θ β h
    exact ⟨_, _, _, hA, hB, hC, hI, hX⟩
  intro α θ β h A B C
  have y_mem (t : ℝ) : rotationY t ∈ SU₂ := by
    refine mem_specialUnitaryGroup_fin_two_iff.mpr ⟨Real.cos (t / 2), Real.sin (t / 2), ?_, ?_⟩
    · simp only [rotationY, Complex.conj_ofReal]
    · rw [Complex.normSq_ofReal, Complex.normSq_ofReal, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have z_mem (t : ℝ) : rotationZ t ∈ SU₂ := by
    refine mem_specialUnitaryGroup_fin_two_iff.mpr ⟨Circle.exp (t / 2), 0, ?_, ?_⟩
    · simp only [rotationZ, Circle.exp_neg, Circle.coe_inv_eq_conj, map_zero, neg_zero]
    · rw [Circle.normSq_coe, map_zero, add_zero]
  have y_zero : rotationY 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotationY]
  have z_zero : rotationZ 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotationZ]
  have hABC : A * B * C = rotationZ α * rotationZ (-α) := by
    dsimp only [A, B, C]
    rw [mul_assoc (rotationZ α), ← mul_assoc (rotationY _), y_add, add_neg_cancel,
      y_zero, one_mul, mul_assoc, z_add, show -((α + β) / 2) + (β - α) / 2 = -α by ring]
  have hX : bitFlip * bitFlip = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bitFlip, Matrix.mul_apply, Fin.sum_univ_two]
  have hXB : bitFlip * B * bitFlip = rotationY (θ / 2) * rotationZ ((α + β) / 2) := by
    calc
      _ = (bitFlip * rotationY (-(θ / 2)) * bitFlip) *
            (bitFlip * rotationZ (-((α + β) / 2)) * bitFlip) := by
        simp only [B, mul_assoc]
        rw [← mul_assoc bitFlip bitFlip, hX, one_mul]
      _ = _ := by rw [x_y, x_z, neg_neg, neg_neg]
  refine ⟨(SU₂).mul_mem (z_mem _) (y_mem _), (SU₂).mul_mem (y_mem _) (z_mem _), z_mem _,
    hABC, ?_, hXB, ?_⟩
  · rw [hABC, z_add, add_neg_cancel, z_zero]
  · rw [mul_assoc A bitFlip B, mul_assoc A _ bitFlip, hXB, h]
    dsimp only [A, C]
    rw [mul_assoc (rotationZ α), ← mul_assoc (rotationY _), y_add, add_halves,
      ← mul_assoc (rotationZ α), mul_assoc, z_add,
      show (α + β) / 2 + (β - α) / 2 = β by ring]

end MathlibExt.QuantumInformation.SingleQubitEuler
