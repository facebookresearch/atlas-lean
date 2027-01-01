/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.CSP.MaxCutSDP
import Mathlib.Tactic.NormNum

open Cslib.Complexity.CSP
open MathlibExt.Combinatorics.Optimization

namespace CSLibExtTest.MaxCutSDP

/-! Max-Cut on the triangle with equal weights: the optimum is `2/3` and the basic SDP value is
`3/4`, so the relaxation is not exact. -/

private noncomputable def triangle : PayoffInstance (Fin 3) (predicatePayoff maxCutPredicate) where
  constraints := PMF.ofFintype (fun c ↦ if c.2 0 < c.2 1 then 1 / 3 else 0) (by
    rw [Fintype.sum_prod_type, Fintype.sum_unique, ← (finTwoArrowEquiv (Fin 3)).symm.sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three]
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp [ENNReal.inv_three_add_inv_three])

private theorem edgeWeight_triangle {u v : Fin 3} (h : u < v) :
    triangle.edgeWeight u v = 1 / 3 := by
  simp [PayoffInstance.edgeWeight, triangle, h, h.not_gt]

private theorem pairs_three : GoemansWilliamson.pairs (Fin 3) = {(0, 1), (0, 2), (1, 2)} := by
  decide

private theorem sdpObjective_triangle (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    GoemansWilliamson.sdpObjective triangle.edgeWeight Y = (3 - (Y 0 1 + Y 0 2 + Y 1 2)) / 6 := by
  rw [GoemansWilliamson.sdpObjective, pairs_three]
  simp [edgeWeight_triangle]
  ring

example : triangle.sdpValue = 3 / 4 := by
  refine triangle.isGreatest_sdpValue_maxCut.unique
    ⟨⟨Matrix.of fun i j ↦ if i = j then 1 else -1 / 2, ⟨?_, by simp⟩, ?_⟩, ?_⟩
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun x ↦ ?_⟩
    · ext i j
      simp [eq_comm]
    · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_three, star_trivial,
        Pi.star_apply]
      simp only [Fin.isValue, reduceIte, Fin.reduceEq]
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]
  · rw [sdpObjective_triangle]
    norm_num [Matrix.of_apply]
  · rintro _ ⟨Y, hY, rfl⟩
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hY.1).2 fun _ ↦ 1
    have hsymm i j : Y i j = Y j i := by simpa using (hY.1.1.apply i j).symm
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial, Pi.star_apply, hY.2,
      hsymm 1 0, hsymm 2 0, hsymm 2 1] at h
    rw [sdpObjective_triangle]
    linarith

example : triangle.optimum = 2 / 3 := by
  have hval x : triangle.value x = ((if x 0 = x 1 then 0 else 1) + (if x 0 = x 2 then 0 else 1) +
      if x 1 = x 2 then 0 else 1) / 3 := by
    have h (a a' : Fin 2) : (a = 1 ↔ a' = 1) ↔ a = a' := by lia
    rw [triangle.value_maxCut, GoemansWilliamson.cutWeight, pairs_three]
    simp [edgeWeight_triangle, h]
    split_ifs <;> norm_num
  refine triangle.isGreatest_optimum.unique ⟨⟨![0, 1, 1], ?_⟩, ?_⟩
  · rw [hval]
    norm_num
  · rintro _ ⟨x, rfl⟩
    rw [hval]
    have h : x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2 := by lia
    split_ifs <;> first | (exfalso; lia) | norm_num

/-! A constraint on a repeated variable is never satisfied, and the relaxation has value `0`. -/

private noncomputable def loop : PayoffInstance (Fin 1) (predicatePayoff maxCutPredicate) :=
  ⟨PMF.pure ((), ![0, 0])⟩

example : loop.sdpValue = 0 := by
  obtain ⟨Y, -, h⟩ := loop.isGreatest_sdpValue_maxCut.1
  have hpairs : GoemansWilliamson.pairs (Fin 1) = ∅ := by decide
  rw [← h, GoemansWilliamson.sdpObjective, hpairs, Finset.sum_empty]

end CSLibExtTest.MaxCutSDP
