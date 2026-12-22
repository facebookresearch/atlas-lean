/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.TaxonRatioInvariance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for the invariance of taxon-ratio fold changes

Two taxa with abundances `(1, 3)` in one sample and `(2, 2)` in the other, measured with the
efficiencies `(5, 1)`: the observed and true ratio changes are both `1/3`. When the efficiencies
differ between the samples, the observed change can differ from the true one: with unit
abundances in both samples and efficiencies `(1, 1)` for one and `(2, 1)` for the other, the
observed ratio changes by the factor `1/2` while the true ratio does not change.
-/

namespace DomainsTest.Biology.Omics.TaxonRatioInvariance

open MathlibExt.Biology.Omics.Normalization Domains.Biology.Omics.MultiplicativeMeasurement

/-- A positive vector on two taxa. -/
noncomputable def pos2 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : PosComposition (Fin 2) :=
  ⟨![x, y], by intro i; fin_cases i <;> simpa⟩

example :
    (expectedComposition (pos2 1 3 one_pos (by norm_num)) (pos2 5 1 (by norm_num) one_pos)).1 0 /
        (expectedComposition (pos2 1 3 one_pos (by norm_num)) (pos2 5 1 (by norm_num) one_pos)).1 1
        / ((expectedComposition (pos2 2 2 two_pos two_pos) (pos2 5 1 (by norm_num) one_pos)).1 0 /
          (expectedComposition (pos2 2 2 two_pos two_pos) (pos2 5 1 (by norm_num) one_pos)).1 1)
      = 1 / 3 := by
  rw [ratio_foldChange_eq]
  simp [pos2]

/-- With efficiencies that differ between the samples, the observed ratio change is `1/2` while
the true ratio change is `1`. -/
example :
    (expectedComposition (pos2 1 1 one_pos one_pos) (pos2 1 1 one_pos one_pos)).1 0 /
        (expectedComposition (pos2 1 1 one_pos one_pos) (pos2 1 1 one_pos one_pos)).1 1 /
        ((expectedComposition (pos2 1 1 one_pos one_pos) (pos2 2 1 two_pos one_pos)).1 0 /
          (expectedComposition (pos2 1 1 one_pos one_pos) (pos2 2 1 two_pos one_pos)).1 1) =
      1 / 2 := by
  simp [expectedComposition_apply, pos2, Fin.sum_univ_two]
  norm_num

end DomainsTest.Biology.Omics.TaxonRatioInvariance
