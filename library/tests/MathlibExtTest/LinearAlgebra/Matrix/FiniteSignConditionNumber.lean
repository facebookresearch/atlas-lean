/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FiniteSignConditionNumber
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! # Tests for finite minimum sign-matrix condition numbers -/

open Matrix.SignConditionNumber
open scoped Matrix

-- A finite value is realized even in order three; this is not restricted to Hadamard orders.
example : ∃ A : SignMatrix 3, conditionNumber A.realize < ⊤ := by
  obtain ⟨A, hA⟩ := minimumConditionNumber_attained ⟨3, by decide⟩
  exact ⟨A, hA ▸ minimumConditionNumber_lt_top ⟨3, by decide⟩⟩

-- It is the *minimum* that is finite, not the condition number of every sign matrix.
-- The matrix of all +1 entries in order two has a nonzero null vector.
example : conditionNumber (SignMatrix.realize (fun _ _ : Fin 2 => false)) = ⊤ ∧
    minimumConditionNumber ⟨2, by decide⟩ < ⊤ := by
  refine ⟨?_, minimumConditionNumber_lt_top _⟩
  let A : SignMatrix 2 := fun _ _ => false
  let T := Matrix.toEuclideanLin A.realize
  apply conditionNumber_eq_top_of_smallest_eq_zero
  change T.singularValues 1 = 0
  by_contra h
  have hp := (T.singularValues_pos_iff_ne_zero 1).mpr h
  have hinj : Function.Injective T := T.injective_iff_forall_lt_finrank_singularValues_pos.mpr
    fun i hi => hp.trans_le (T.singularValues_antitone (by simpa [Nat.lt_succ_iff] using hi))
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hv : T v = T 0 := by
    rw [map_zero]
    ext i
    change (A.realize *ᵥ ![1, -1]) i = 0
    norm_num [A, SignMatrix.realize, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) (hinj hv)
  norm_num [v] at h0
