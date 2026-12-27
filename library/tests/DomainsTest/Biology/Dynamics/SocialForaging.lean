/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SocialForaging

/-! # Two-site tests for deterministic recruitment -/

noncomputable section

open MathlibExt.Biology.Dynamics.AsymmetricESS (IsMixed)
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate)
open MathlibExt.Biology.Dynamics.SocialForaging

private def response (_ : Fin 2) := mmRate 1 1
private def edge : Fin 2 → ℝ := ![1, 0]

private theorem response_bounds : IsResponse response :=
  isResponse_mmRate (K := fun _ => 1) (fun _ => one_pos)

private theorem edge_mixed : IsMixed edge := by
  constructor
  · intro i
    fin_cases i <;> norm_num [edge]
  · norm_num [edge, Fin.sum_univ_two]

example : reward response edge = 1 / 2 := by
  norm_num [reward, response, edge, mmRate, Fin.sum_univ_two]

-- Full communication may leave the second site empty.
private theorem edge_fixed : recruit response 1 edge = edge := by
  apply (recruit_one_eq_self_iff response_bounds edge_mixed).2
  intro i
  fin_cases i <;> norm_num [edge, reward, response, mmRate, Fin.sum_univ_two]

example : (1 / (1 + edge 0)) ^ 2 = (reward response edge) ^ 2 :=
  sq_return_eq_of_mmRate_fixed (K := fun _ => 1) (fun _ => one_pos) edge_mixed edge_fixed
    (i := 0) (by norm_num [edge])

-- With no communication, half the failures visit the empty site.
example : recruit response 0 edge 1 = 1 / 4 := by
  norm_num [recruit, reward, response, edge, mmRate, Fin.sum_univ_two]

example : IsMixed (recruit response (1 / 2) edge) ∧ 0 < recruit response (1 / 2) edge 1 := by
  exact ⟨isMixed_recruit response_bounds edge_mixed (by norm_num),
    recruit_pos response_bounds edge_mixed (by norm_num) 1⟩

example : 1 - (2 : ℝ) / (2 + 1) ≤ 1 / (1 + 2) :=
  failure_le (by norm_num) le_rfl (by norm_num)
