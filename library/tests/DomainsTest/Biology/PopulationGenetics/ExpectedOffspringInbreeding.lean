/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.ExpectedOffspringInbreeding
import Mathlib.Tactic.NormNum

/-! # Selfing and outcrossing among unrelated founders -/

namespace DomainsTest.Biology.PopulationGenetics.ExpectedOffspringInbreeding

open MathlibExt.Biology.StatisticalGenetics.Kinship
open MathlibExt.Probability.FiniteProbability

private def founders : Pedigree 2 where
  parents _ := none
  parents_lt _ _ h := by contradiction

-- A single candidate is drawn twice with certainty.
example :
    expectation (fun _ : Fin 1 × Fin 1 => (1 : ℝ))
      (fun _ => (founders.withOffspring 0 0).inbreeding (Fin.last 2)) = 1 / 2 := by
  have h := (founders.expected_offspring_inbreeding (n := 1) le_rfl (fun _ => 0)
    (fun _ => 1) (fun _ => zero_le_one) (by simp)).2.2.1
  simpa [Pedigree.geneDropKinship_eq_kinship,
    founders.kinship_self_of_parents_eq_none (i := 0) rfl] using h

-- With two equally likely founders only the two diagonal pairs contribute.
example :
    expectation (fun _ : Fin 2 × Fin 2 => (1 / 2 : ℝ) * (1 / 2))
      (fun ij => (founders.withOffspring ij.1 ij.2).inbreeding (Fin.last 2)) = 1 / 4 := by
  refine (founders.expected_offspring_inbreeding (n := 2) (by decide) id
    (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two])).2.2.1.trans ?_
  have h : (0 : Fin 2) < 1 := by decide
  norm_num [Fin.sum_univ_two, Pedigree.geneDropKinship_eq_kinship,
    founders.kinship_self_of_parents_eq_none (i := 0) rfl,
    founders.kinship_self_of_parents_eq_none (i := 1) rfl,
    founders.kinship_of_lt_of_parents_eq_none h rfl,
    founders.kinship_of_gt_of_parents_eq_none h rfl]

end DomainsTest.Biology.PopulationGenetics.ExpectedOffspringInbreeding
