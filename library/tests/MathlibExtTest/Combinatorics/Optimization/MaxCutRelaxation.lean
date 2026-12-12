/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Optimization.MaxCutRelaxation
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

open Real MathlibExt.Combinatorics.Optimization.GoemansWilliamson

namespace MathlibExtTest.Combinatorics.Optimization.MaxCutRelaxation

/-- One edge `{0, 1}` of weight `1`. -/
def edgeWeight : Fin 2 → Fin 2 → ℝ := fun _ _ => 1

/-- The cut `{0}` of the single edge has weight `1`. -/
theorem cutWeight_single : cutWeight edgeWeight {0} = 1 := by
  simp [cutWeight, pairs, edgeWeight, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Non-vacuity: the relaxation value of the single edge is at least `1` in `ℝ^1`. -/
example : 1 ≤ relaxationValue edgeWeight 1 := by
  have h := cutWeight_le_relaxationValue (m := 1) Nat.one_pos edgeWeight {0}
  rwa [cutWeight_single] at h

/-- The term-by-term bound applies to the antipodal embedding of the cut `{0}`. -/
example : gwConstant * vectorObjective edgeWeight
      (fun i => cutSign ({0} : Finset (Fin 2)) i • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≤
    hyperplaneExpectation edgeWeight
      (fun i => cutSign ({0} : Finset (Fin 2)) i • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
  gwConstant_mul_vectorObjective_le (fun _ _ => zero_le_one)
    (vectorObjective_cutSign_single Nat.one_pos edgeWeight {0}).1

/-- The identity matrix is feasible for the semidefinite program (orthonormal vectors). -/
theorem sdpFeasible_one : SDPFeasible (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  ⟨Matrix.PosSemidef.one, fun i => by simp⟩

/-- Non-vacuity: the identity is the Gram matrix of unit vectors in some `ℝ^m`. -/
example : ∃ m : ℕ, ∃ v : Fin 3 → EuclideanSpace ℝ (Fin m), (∀ i, ‖v i‖ = 1) ∧
    Matrix.gram ℝ v = 1 :=
  exists_gram_eq_of_sdpFeasible sdpFeasible_one

/-- Dimension-bounded characterization: the `3 × 3` identity is the Gram matrix of unit vectors in
`ℝ^3` and in zero-padded `ℝ^5`. -/
example : ∃ v : Fin 3 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖v i‖ = 1) ∧ Matrix.gram ℝ v = 1 :=
  (sdpFeasible_iff_exists_unit_vectors (m := 3) (by simp) (1 : Matrix (Fin 3) (Fin 3) ℝ)).mp
    sdpFeasible_one

example : ∃ v : Fin 3 → EuclideanSpace ℝ (Fin 5), (∀ i, ‖v i‖ = 1) ∧ Matrix.gram ℝ v = 1 :=
  (sdpFeasible_iff_exists_unit_vectors (m := 5) (by simp) (1 : Matrix (Fin 3) (Fin 3) ℝ)).mp
    sdpFeasible_one

/-- Negative case: a diagonal matrix with entry `2` is not the Gram matrix of unit vectors. -/
example : ¬ ∃ v : Fin 2 → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖v i‖ = 1) ∧ Matrix.gram ℝ v = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [← sdpFeasible_iff_exists_unit_vectors (m := 2) (by simp)]
  intro h
  have h0 := h.2 0
  simp at h0

end MathlibExtTest.Combinatorics.Optimization.MaxCutRelaxation
