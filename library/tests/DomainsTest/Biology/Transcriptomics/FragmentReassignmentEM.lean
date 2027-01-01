/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Transcriptomics.FragmentReassignmentEM
public import DomainsTest.Biology.Transcriptomics.FragmentReassignment

/-! # Boundary values and posterior support for the reassignment EM updates -/

open Domains.Biology.Transcriptomics.FragmentReassignment
namespace DomainsTest.Biology.Transcriptomics.FragmentReassignment

-- The unique hit supports the first proportion. The prior supports only the second θ.
private def single : ReassignmentData (Fin 1) (Fin 2) where
  q := fun _ => ![1, 0]
  aligned := fun _ => {0}
  a := 0
  b := ![0, 1]
  q_nonneg _ j := by fin_cases j <;> norm_num
  q_eq_zero_of_notMem _ j h := by fin_cases j <;> simp_all
  a_nonneg _ := le_rfl
  b_nonneg j := by fin_cases j <;> norm_num

-- Both updates lie on the boundary, but all zero coordinates have zero weight.
example : single.extendedMObjective (fun _ => ![1, 0]) ![1, 0] ![0, 1] = 0 := by
  norm_num [ReassignmentData.extendedMObjective, single, ReassignmentData.y, Fin.sum_univ_two]

-- A missing coordinate with a positive pseudo-count has value minus infinity.
example : single.extendedMObjective (fun _ => ![1, 0]) ![1, 0] ![1, 0] = ⊥ := by
  norm_num [ReassignmentData.extendedMObjective, single, ReassignmentData.y, Fin.sum_univ_two]

-- For the two equal-quality hits, the posterior on transcript 1 after the first update
-- inherits a contribution from the uniquely assigned fragment.
example : (1 / 6 : ℝ) * (5 / 12) / ((5 / 18) * (5 / 12) + (19 / 45) * (23 / 60)) ≤
    D3.eStep (D3.piStep x1) (D3.thetaStep x1) 1 1 := by
  have hq : ∀ j ∈ D3.aligned 1, D3.q 1 j = 1 / 2 := by
    intro j hj
    fin_cases j <;> simp_all [D3]
  obtain ⟨_, _, _, _, _, _, _, _, heq⟩ := D3.reassignment_em isDist_π0 isDist_θ0
    (fun j => by fin_cases j <;> norm_num [π0]) (fun j => by fin_cases j <;> norm_num [θ0])
    q_pos hY 1
  have b := (heq 1 (by decide) (1 / 2) hq).2.2 (by decide) 1 (by decide)
  rw [Function.iterate_one, ReassignmentData.emStep, eStep_eq, piStep_x1, thetaStep_x1,
    show D3.uniqueCount 1 = 1 by decide] at b
  rw [piStep_x1, thetaStep_x1]
  norm_num [D3, Fin.sum_univ_three] at b ⊢
  exact b

end DomainsTest.Biology.Transcriptomics.FragmentReassignment
