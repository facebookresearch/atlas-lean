/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.DrugSanctuaryBranchingPopulationGFEqProd

/-! # Checks of the branching property for empty and mixed initial populations -/

open Domains.Biology.CancerGenomics.DrugSanctuaryBranching
open WantedExt.Biology.CancerGenomics.DrugSanctuaryBranchingWanted

variable {P : Params} (hP : P.IsValid) {x : CellType → ℝ} (hx : x ∈ Set.Icc 0 1)
    {t : ℝ} (ht : 0 ≤ t)

include hx ht in
example : populationGF P hP x 0 t = 1 := by
  simp [populationGF_eq_prod P hP x hx _ ht]

-- The two types need not be distinct, so this also tests repeated cells.
include hx ht in
example (i j : CellType) :
    populationGF P hP x (Pi.single i 2 + Pi.single j 1) t =
      generatingFunction P hP x i t ^ 2 * generatingFunction P hP x j t := by
  rw [populationGF_eq_prod P hP x hx _ ht]
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  simp [Pi.single_apply, pow_ite]
