/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.CoupledNilpotentBlockPattern
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the directly coupled block pattern -/

open Matrix

namespace CoupledPatternTest

-- A strictly upper triangular block gives a nonsymmetric input pattern. Only its directed
-- edge is copied on the diagonal; the new inter-block edges run in both directions.
private def edge : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
private def edgePattern (a b : Fin 2) : Prop := a = 0 ∧ b = 1

private lemma edge_support (a b : Fin 2) : edge a b ≠ 0 ↔ edgePattern a b := by
  fin_cases a <;> fin_cases b <;> norm_num [edge, edgePattern]

private lemma edge_index : nilpotencyClass edge = 2 := by
  refine nilpotencyClass_eq_succ_iff.mpr ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [edge, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1) h
    norm_num [edge] at hh

example : ∃ C : Matrix (Option (Fin 2) × Fin 2) (Option (Fin 2) × Fin 2) ℝ,
    (∀ i j, C i j ≠ 0 ↔ Matrix.bvtCoupledPattern 3 edgePattern i j) ∧
    IsNilpotent C ∧ nilpotencyClass C ≤ 6 := by
  exact Matrix.exists_isNilpotent_bvtCoupledPattern (m := 3) (k := 2) (by norm_num) edgePattern
    ⟨edge, edge_support, pos_nilpotencyClass_iff.mp (by rw [edge_index]; norm_num), edge_index⟩

-- At m = 2 the exceptional return weight vanishes, so the concrete construction would
-- miss a required position; the theorem excludes this case.
example : Matrix.bvtCoupledPattern 2 edgePattern (some 0, 0) (none, 0) ∧
    Matrix.bvtCoupledCopies 2 edge (some 0, 0) (none, 0) = 0 := by
  norm_num [Matrix.bvtCoupledPattern, Matrix.bvtCoupledCopies]

end CoupledPatternTest

namespace CoupledNumericTest

private abbrev sample : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, -1]

example : sample ^ 2 = 0 ∧ sample 0 0 = 1 := by
  refine ⟨?_, rfl⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two, sample]

-- One entry per branch of interest; an off-tip upper entry also tests the rank-one link.
example :
    let M := bvtCoupledCopies 4 sample
    M (none, 0) (some 0, 0) = 1 ∧ M (some 0, 0) (none, 0) = -2 ∧
      M (some 1, 0) (none, 0) = 1 ∧ M (some 2, 1) (some 2, 0) = -1 ∧
      M (some 2, 1) (some 1, 0) = 0 ∧ M (none, 1) (some 0, 0) = 0 := by
  norm_num [bvtCoupledCopies, sample]

private abbrev coupled := bvtCoupledCopies 3 sample

-- Block order: hub, exceptional spoke, ordinary spoke.
private def blocks (h k a b c d : ℝ) : (Option (Fin 2) × Fin 2 → ℝ)
  | (none, i) => ![h, k] i
  | (some j, i) => ![![a, b], ![c, d]] j i

private lemma blocks_eta (x : (Option (Fin 2) × Fin 2 → ℝ)) :
    blocks (x (none, 0)) (x (none, 1)) (x (some 0, 0)) (x (some 0, 1))
      (x (some 1, 0)) (x (some 1, 1)) = x := by
  funext ⟨o, i⟩
  fin_cases o <;> fin_cases i <;> rfl

private lemma mulVec_blocks (h k a b c d : ℝ) :
    coupled *ᵥ blocks h k a b c d =
      blocks (h + k + a + c) (-(h + k)) (a + b - h) (-(a + b)) (c + d + h) (-(c + d)) := by
  have sum_spokes (f : Fin (3 - 1) → ℝ) : (∑ i, f i) = f 0 + f 1 := Fin.sum_univ_two f
  funext ⟨o, i⟩
  fin_cases o <;> fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_option,
      sum_spokes, Fin.sum_univ_two, coupled, bvtCoupledCopies, sample, blocks] <;> ring

-- Squaring makes the two spoke blocks opposites, regardless of the initial vector.
private lemma sq_mulVec_blocks (h k a b c d : ℝ) :
    coupled ^ 2 *ᵥ blocks h k a b c d =
      blocks (2 * a + b + 2 * c + d) (-(a + c)) (-(2 * h + k + a + c)) h
        (2 * h + k + a + c) (-h) := by
  rw [sq, ← Matrix.mulVec_mulVec, mulVec_blocks, mulVec_blocks]
  congr 1 <;> ring

private lemma fifth_mulVec_blocks (h k a b c d : ℝ) :
    let t := a + b + c + d
    coupled ^ 5 *ᵥ blocks h k a b c d = blocks 0 0 (-t) t t (-t) := by
  dsimp only
  rw [show (5 : ℕ) = 1 + (2 + 2) by rfl, pow_add coupled 1 (2 + 2), pow_add coupled 2 2,
    pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    sq_mulVec_blocks, sq_mulVec_blocks, mulVec_blocks]
  congr 1 <;> ring

-- From the ordinary tip to the exceptional tip the fifth power has coefficient -1.
example : coupled ^ 5 ≠ 0 := by
  intro hz
  have he := congrFun (fifth_mulVec_blocks 0 0 0 0 1 0) (some 0, 0)
  rw [hz, Matrix.zero_mulVec] at he
  norm_num [blocks] at he

example : coupled ^ 6 = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [Matrix.zero_mulVec, ← blocks_eta x, show 6 = 1 + 5 by rfl, pow_add, pow_one,
    ← Matrix.mulVec_mulVec, fifth_mulVec_blocks, mulVec_blocks]
  simp only [neg_add_cancel, add_neg_cancel, zero_add, add_zero, sub_zero, neg_zero]
  exact blocks_eta 0

end CoupledNumericTest
