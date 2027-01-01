/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.HegselmannKrauseEnergy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two agents at the confidence threshold

Opinions zero and two move to their midpoint for radius two. This realizes equality in the
factor-four bound. At radius one the two ordered distances are both capped.
-/

open OpinionEnergy WantedExt.Dynamics.HegselmannKrause MathlibExt.Probability.Networks

namespace MathlibExtTest.Dynamics.OpinionEnergy

local notation "Line" => EuclideanSpace ℝ (Fin 1)

private noncomputable def start (i : Fin 2) : Line :=
  WithLp.toLp 2 (fun _ => if i = 0 then 0 else 2)

private noncomputable def midpoint (_ : Fin 2) : Line := WithLp.toLp 2 (fun _ => 1)

private lemma at_threshold : updates 2 start midpoint := by
  have full (i) : confidenceNeighbors 2 start i = Finset.univ := by
    ext j
    simp only [confidenceNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
    fin_cases i <;> fin_cases j <;> norm_num [EuclideanSpace.real_norm_sq_eq, start]
  intro i k
  rw [degrootOpinion_succ 0, degrootOpinion_zero]
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, confidenceWeights, full, start, midpoint]

example : energy 1 start = 2 := by
  norm_num [energy, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq, start]

example : energy 2 start - energy 2 midpoint = 8 ∧
    4 * ∑ i, ‖midpoint i - start i‖ ^ 2 = energy 2 start - energy 2 midpoint := by
  refine ⟨?_, le_antisymm (dissipation (by norm_num) at_threshold).2 ?_⟩ <;>
    norm_num [energy, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq, start, midpoint]

end MathlibExtTest.Dynamics.OpinionEnergy
