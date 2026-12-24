/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Epidemiology.DistributedDelayCTL
import Mathlib.Tactic.NormNum

/-! # Threshold and constant-history tests for the distributed-delay CTL model -/

open Domains.Biology.Epidemiology.DistributedDelayCTL
open MathlibExt.Analysis.ODE.DistributedDelayLinear (IsDelayKernel)

namespace DomainsTest.Biology.Epidemiology.DistributedDelayCTL

private theorem uniformKernel : IsDelayKernel 1 (fun _ => 1) := by
  refine ⟨fun _ _ => zero_le_one, intervalIntegrable_const, ?_⟩
  simp

private def rates (s : ℝ) (hs : 0 < s) : CTLParameters := by
  refine ⟨s, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, fun _ => 1, fun _ => 1, hs,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, uniformKernel, uniformKernel⟩
  all_goals norm_num

-- At the first threshold the immune-free formula has zero infected cells.
example : (rates 1 one_pos).viralNumber = 1 := by norm_num [CTLParameters.viralNumber, rates]

example : (rates 1 one_pos).IsCTLSolution (fun _ => (1, 0, 0, 0)) := by
  rw [CTLParameters.constantSolution_iff]
  norm_num [rates]

-- At the second threshold the infected state has zero CTLs.
example : (rates 2 (by norm_num)).responseNumber = 1 := by
  norm_num [CTLParameters.responseNumber, rates]

example : (rates 2 (by norm_num)).IsCTLSolution (fun _ => (1, 1, 1, 0)) := by
  rw [CTLParameters.constantSolution_iff]
  norm_num [rates]

-- Above both thresholds all three constant solutions coexist.
example : let P := rates 3 (by norm_num)
    P.IsCTLSolution (fun _ => (3, 0, 0, 0)) ∧ P.IsCTLSolution (fun _ => (1, 2, 2, 0)) ∧
    P.IsCTLSolution (fun _ => (3/2, 1, 1, 1/2)) := by
  norm_num [CTLParameters.constantSolution_iff, rates]

end DomainsTest.Biology.Epidemiology.DistributedDelayCTL
