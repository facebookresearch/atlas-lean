/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.Covariance
import Mathlib.Tactic.NormNum

/-! # The single-shift diagonal and two coincident shifts -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example (t : ℝ) (S : Finset ℕ) :
    ∑ n ∈ S, varianceTerm (m := 1) (fun _ => 1) (fun _ => t) 2 n ≤
      Real.log ‖riemannZeta 2‖ := by
  simpa using sum_variance_le (m := 1) (σ := 2) (by norm_num) (fun _ => 1) (fun _ => t) S

example (t : ℝ) :
    HasSum (varianceTerm (m := 2) (fun _ => 1) (fun _ => t) 2)
      (4 * Real.log ‖riemannZeta 2‖) := by
  have h := hasSum_variance (m := 2) (σ := 2) (by norm_num) (fun _ => 1) (fun _ => t)
  norm_num [Fin.sum_univ_two] at h
  convert h using 1
  ring

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
