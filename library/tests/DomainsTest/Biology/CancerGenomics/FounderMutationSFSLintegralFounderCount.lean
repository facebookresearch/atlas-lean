/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.FounderMutationSFSLintegralFounderCount

open MeasureTheory Real
open scoped ENNReal
open Domains.Biology.CancerGenomics.FounderMutationSFS
open WantedExt.Biology.CancerGenomics.FounderMutationSFSWanted

-- The half-frequency threshold gives `2 / π` even at a non-unit scale.
example : ∫⁻ e, (founderCount 7 (1 / 2) (1 / 2) e : ℝ≥0∞) ∂arrivalLaw =
    ENNReal.ofReal (2 / π) := by
  rw [lintegral_founderCount (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), founderSFS_half]
  norm_num

-- At frequency `1 / 5`, the factor `(1 / f - 1) ^ (1 / 2)` doubles the expectation.
example : ∫⁻ e, (founderCount 1 (1 / 2) (1 / 5) e : ℝ≥0∞) ∂arrivalLaw =
    ENNReal.ofReal (4 / π) := by
  rw [lintegral_founderCount (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num),
    founderSFS_half, ← Real.sqrt_eq_rpow]
  norm_num
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h]
  congr 1
  ring
