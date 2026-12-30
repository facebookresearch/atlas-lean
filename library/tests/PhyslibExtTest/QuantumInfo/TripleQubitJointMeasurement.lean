/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.TripleQubitJointMeasurement

open PhyslibExt.QuantumInfo.TripleQubit
open scoped RealInnerProductSpace

namespace PhyslibExtTest.QuantumInfo.TripleQubitJointMeasurement

/-- Euclidean space of Bloch vectors. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Three identical sharp measurements along the first Pauli axis. -/
private def sharp : V := WithLp.toLp 2 ![1, 0, 0]

private lemma unit_sharp : ‖sharp‖ = 1 := by
  have h : ‖sharp‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; norm_num [sharp, Fin.sum_univ_three]
  nlinarith [norm_nonneg sharp]

-- The origin would cost six. The nonzero center −a gives equality at four, with three
-- coincident vertices and no strict positivity assumptions.
example : HasJointMeasurement (fun _ ↦ sharp) := by
  apply (hasJointMeasurement_iff _).mpr; refine ⟨-sharp, ?_⟩
  have h : sharp + sharp + sharp - -sharp = (4 : ℝ) • sharp := by module
  have h₁ : sharp - sharp - sharp - -sharp = 0 := by abel
  have h₂ : -sharp + sharp - sharp - -sharp = 0 := by abel
  have h₃ : -sharp - sharp + sharp - -sharp = 0 := by abel
  simp only [h, h₁, h₂, h₃, norm_smul, unit_sharp, norm_zero]; norm_num

/-- Three orthogonal noisy Pauli directions. -/
private noncomputable def axes (i : Fin 3) : V := WithLp.toLp 2 (Pi.single i (3 / 5))

/-- The four signed sums for the noisy axes. -/
private noncomputable def vertices : Fin 4 → V :=
  ![axes 0 + axes 1 + axes 2, axes 0 - axes 1 - axes 2,
    -axes 0 + axes 1 - axes 2, -axes 0 - axes 1 + axes 2]

private lemma balanced : ∑ i, vertices i = 0 := by simp [Fin.sum_univ_four, vertices]; abel
private lemma radius (i : Fin 4) : ‖vertices i‖ ^ 2 = 27 / 25 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  fin_cases i <;> norm_num [vertices, axes, Pi.single_apply]

-- All three vectors have length 3 / 5 < 1. No center works: the equally distant, balanced
-- tetrahedral vertices give a lower bound on the sum of distances at *every* point.
example : ¬HasJointMeasurement axes := by
  intro h
  obtain ⟨x, hx⟩ := (hasJointMeasurement_iff _).mp h
  have bound : ∑ i, ‖vertices i - x‖ ≤ 4 := by
    simpa [vertices, Fin.sum_univ_four, add_assoc] using hx
  let r := ‖vertices 0‖
  have hr (i : Fin 4) : ‖vertices i‖ = r := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (radius i).trans (radius 0).symm
  have one : 1 < r := by have := radius 0; dsimp [r]; nlinarith [norm_nonneg (vertices 0)]
  have each (i : Fin 4) : r^2 - ⟪vertices i, x⟫ ≤ r * ‖vertices i - x‖ := by
    simpa only [inner_sub_right, real_inner_self_eq_norm_sq, hr] using
      real_inner_le_norm (vertices i) (vertices i - x)
  have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ each i)
  rw [Finset.sum_sub_distrib, ← sum_inner, balanced, ← Finset.mul_sum] at e
  norm_num at e; nlinarith [mul_le_mul_of_nonneg_left bound (by linarith : 0 ≤ r)]

end PhyslibExtTest.QuantumInfo.TripleQubitJointMeasurement
