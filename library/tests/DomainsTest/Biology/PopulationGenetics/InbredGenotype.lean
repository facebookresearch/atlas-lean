/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.InbredGenotype
import Domains.Biology.StatisticalGenetics.Kinship
import Mathlib.Tactic.Positivity

/-! # Tests of the inbred genotype law at both endpoints and on pedigrees -/

open Domains.Biology.PopulationGenetics
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open MathlibExt.Biology.StatisticalGenetics.Kinship
open ProbabilityTheory
open WantedExt.Biology.SingleClassHBDWanted (emission)

namespace DomainsTest.Biology.PopulationGenetics

variable {A : Type*} (p : PMF A)

private theorem unrelated :
    inbredGenotype p 0 = (iidGenotype p).map (fun g => s(g.1, g.2)) := by
  simp [inbredGenotype, emission, offspring_eq_iidGenotype, gamete_iidGenotype]

private theorem completeIBD : inbredGenotype p 1 = p.map (fun a => s(a, a)) := by
  simp [inbredGenotype, emission]

-- Every gene-dropping coefficient is an admissible input and gives the indicated weights.
private theorem pedigreeMixture {n : ℕ} (P : Pedigree n) (i : Fin n) :
    ∃ F : unitInterval, (F : ℝ) = P.inbreeding i ∧ ∀ g,
      (inbredGenotype p F g).toReal = P.inbreeding i * (emission p true g).toReal +
        (1 - P.inbreeding i) * (emission p false g).toReal := by
  have hF : P.inbreeding i ∈ unitInterval := by
    unfold Pedigree.inbreeding Pedigree.ibd
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq
      (Finset.card_univ.trans Pedigree.card_coins)
  let F : unitInterval := ⟨P.inbreeding i, hF⟩
  let q := (bernoulliMeasure true false F).toPMF
  have ht : (q true).toReal = P.inbreeding i :=
    bernoulliMeasure_real_apply_of_mem_of_notMem F (measurableSet_singleton true)
      (by simp) (by simp)
  have hf : (q false).toReal = 1 - P.inbreeding i :=
    bernoulliMeasure_real_apply_of_notMem_of_mem F (measurableSet_singleton false)
      (by simp) (by simp)
  refine ⟨F, rfl, fun g => ?_⟩
  change ((q.bind (emission p)) g).toReal = _
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    ENNReal.toReal_add (ENNReal.mul_ne_top (q.apply_ne_top _) ((emission p true).apply_ne_top _))
      (ENNReal.mul_ne_top (q.apply_ne_top _) ((emission p false).apply_ne_top _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ht, hf]

end DomainsTest.Biology.PopulationGenetics
