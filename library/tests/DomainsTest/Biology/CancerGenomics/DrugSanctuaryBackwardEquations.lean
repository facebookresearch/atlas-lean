/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DrugSanctuaryBackwardEquations
import DomainsTest.Biology.CancerGenomics.DrugSanctuaryBranching
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Tests of the drug-sanctuary backward equations

Check a nonzero initial slope with mutation and migration, and the full extinction curve
for a death-only lineage.
-/

open Set
open Domains.Biology.CancerGenomics.DrugSanctuaryBranching
open DomainsTest.Biology.CancerGenomics.DrugSanctuaryBranching
open WantedExt.Biology.CancerGenomics.DrugSanctuaryBranchingWanted

namespace DomainsTest.Biology.CancerGenomics.DrugSanctuaryBackwardEquations

example : HasDerivWithinAt
    (generatingFunction P₀ hP₀ (fun k => if k.1 = 0 then 1 / 2 else 0) (0, 0))
    (-1 / 40) (Ici 0) 0 := by
  have h := isBackwardSolution_generatingFunction P₀ hP₀
    (fun k => if k.1 = 0 then 1 / 2 else 0) (by
      constructor <;> intro k <;> by_cases hk : k.1 = 0 <;> norm_num [hk])
  have hd := h.2.2 0 le_rfl
  rw [h.1] at hd
  rw [← backwardField_P₀_half]
  exact hasDerivWithinAt_pi.mp hd (0, 0)

private lemma hPdeath : Pdeath.IsValid := by
  constructor <;> first | (intro j; fin_cases j <;> norm_num [Pdeath]) | norm_num [Pdeath]

example (k : CellType) {t : ℝ} (ht : 0 ≤ t) :
    generatingFunction Pdeath hPdeath 0 k t = 1 - Real.exp (-t) := by
  have h := isBackwardSolution_generatingFunction Pdeath hPdeath 0 ⟨le_rfl, zero_le_one⟩
  exact congrFun (h.eqOn isBackwardSolution_death ht) k

end DomainsTest.Biology.CancerGenomics.DrugSanctuaryBackwardEquations
